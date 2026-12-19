"""A directed, source-conditioned ablation for MaleCNS body pairs only."""

from collections import deque
from math import fsum


def _depths(n, edges, sources):
    adjacency = [[] for _ in range(n)]
    for i, j in edges:
        adjacency[i].append(j)
    distance = [-1] * n
    queue = deque(sources)
    for i in sources:
        distance[i] = 0
    while queue:
        i = queue.popleft()
        for j in adjacency[i]:
            if distance[j] < 0:
                distance[j] = distance[i] + 1
                queue.append(j)
    return distance


def _currents(edges, signs, sources, targets):
    """Steady flow with 15% restart at visual inputs and forced restart at sinks.

    Transition probabilities use absolute contact counts. Exclude restart
    arcs from the current. A physical arc is on a loop iff its head can
    reach its tail in the retained graph. Bitset transitive closure includes
    paths of positive length only.
    """
    n = len(signs)
    reach, strength = [0] * n, [0] * n
    for (i, j), w in edges.items():
        reach[i] |= 1 << j
        strength[i] += w
    for k in range(n):
        through = 1 << k
        for i in range(n):
            if reach[i] & through:
                reach[i] |= reach[k]

    transition = [(i, j, 0.85 * w / strength[i]) for (i, j), w in edges.items()]
    stationary = [0.0] * n
    for _ in range(300):
        nxt = [0.0] * n
        for i, j, p in transition:
            nxt[j] += stationary[i] * p
        restart = (1.0 - fsum(nxt)) / len(sources)
        for i in sources:
            nxt[i] += restart
        drift = fsum(abs(a - b) for a, b in zip(nxt, stationary))
        stationary = nxt
        if drift < 1e-13:
            break
    else:
        raise ArithmeticError("stationary flow failed to converge")

    flux = {(i, j): stationary[i] * p for i, j, p in transition}
    # Node indices increase with soma z. Count each unordered pair once.
    pairs = sorted({(min(i, j), max(i, j)) for i, j in edges if i != j})
    differences, loop = [], []
    for i, j in pairs:
        f, b = flux.get((i, j), 0.0), flux.get((j, i), 0.0)
        if (reach[i] >> j) & (reach[j] >> i) & 1:
            loop.append(abs(f - b))
        differences.append(signs[i] * f - signs[j] * b)
    mean = fsum(differences) / max(1, len(pairs))
    variance = fsum((x - mean) ** 2 for x in differences) / max(1, len(pairs))
    skew = (fsum((x - mean) ** 3 for x in differences) / len(pairs)
            / (variance ** 1.5)) if variance else None

    depth = _depths(n, edges, sources)
    return {
        "edges": len(edges),
        "reachable_nodes": sum(d >= 0 for d in depth),
        "reachable_descending": sum(depth[i] >= 0 for i in targets),
        "descending_stationary_mass": fsum(stationary[i] for i in targets),
        "stationarity_l1_step": drift,
        "cyclic_nodes": sum((mask >> i) & 1 for i, mask in enumerate(reach)),
        "J_loop": fsum(loop),
        "chiral_skewness": skew,
    }


def ablate(weights, signs, sources, targets):
    """Weights indexed by ordered body pairs. Zero signs denote unknown polarity."""
    n = len(signs)
    if (not sources or any(s not in (-1, 0, 1) for s in signs)
            or any(w <= 0 for w in weights.values())):
        raise ValueError("invalid polarity, empty source set or nonpositive weight")
    active = {(i, j): w for (i, j), w in weights.items() if signs[i]}
    depth = _depths(n, active, sources)
    reachable = {(i, j): w for (i, j), w in active.items() if depth[i] >= 0}
    no_feedback = {(i, j): w for (i, j), w in reachable.items() if depth[i] <= depth[j]}
    dag = {(i, j): w for (i, j), w in no_feedback.items() if depth[i] < depth[j]}
    backward = len(reachable) - len(no_feedback)
    metrics = {label: _currents(edges, signs, sources, targets)
               for label, edges in (("full_recurrent", active), ("no_feedback", no_feedback),
                                    ("feedforward_dag", dag))}
    # All shortest paths increase distance strictly. Removing lateral edges
    # is necessary for a DAG, but must preserve reachability from these inputs.
    if metrics["feedforward_dag"]["cyclic_nodes"] or _depths(n, dag, sources) != depth:
        raise ArithmeticError("BFS layering invariant failed")
    return {
        "nodes": n, "visual": len(sources), "descending": len(targets),
        "positive": signs.count(1), "negative": signs.count(-1), "unknown": signs.count(0),
        "induced_edges": len(weights), "reachable_edges": len(reachable),
        "backward_edges": backward, "lateral_edges": len(no_feedback) - len(dag),
        "backward_fraction_reachable": backward / len(reachable) if reachable else None,
        **metrics,
    }
