# SPDX-License-Identifier: Apache-2.0
"""Configuration class for Caelis (3-Body Cayley Triangle Hyperspherical Model)."""

from __future__ import annotations

from typing import Any

from transformers import PretrainedConfig


class CaelisConfig(PretrainedConfig):
    """Configuration for `CaelisModel` and `CaelisForRelationalClassification`.

    Caelis operates natively on the unit hypersphere S^{d-1} with skew-symmetric
    Woodbury-Cayley orthogonal transport, Walsh-Hadamard isotropic mixing, and
    exact SO(d)-invariant 3-body Cayley-Menger triangle relational lifts.
    """

    model_type = "caelis"

    def __init__(
        self,
        node_input_dim: int = 12,
        edge_input_dim: int = 9,
        d_model: int = 64,
        d_edge: int = 32,
        n_layers: int = 2,
        n_heads: int = 4,
        d_ff: int = 128,
        cayley_rank: int = 4,
        cayley_alpha: float = 0.5,
        num_labels: int = 4,
        use_triangle_lift: bool = True,
        use_geometric_cayley_menger: bool = True,
        use_bidirectional_triangles: bool = True,
        use_existential_2hop_lift: bool = True,
        use_node_readout: bool = True,
        norm_eps: float = 1e-6,
        logit_scale_init: float = 4.0,
        cls_scale_init: float = 6.0,
        dropout: float = 0.0,
        architectures: list[str] | None = None,
        auto_map: dict[str, str] | None = None,
        **kwargs: Any,
    ) -> None:
        if d_model <= 0 or (d_model & (d_model - 1)) != 0:
            raise ValueError(f"d_model must be a positive power of two for Walsh-Hadamard mixing, got {d_model}")
        if d_model % n_heads != 0:
            raise ValueError(f"d_model ({d_model}) must be divisible by n_heads ({n_heads})")
        if d_edge <= 0 or (d_edge & (d_edge - 1)) != 0:
            raise ValueError(f"d_edge must be a positive power of two, got {d_edge}")
        if n_layers < 1:
            raise ValueError(f"n_layers must be >= 1, got {n_layers}")
        if cayley_rank < 1 or 2 * cayley_rank > d_model:
            raise ValueError(f"cayley_rank ({cayley_rank}) must satisfy 1 <= 2*rank <= d_model ({d_model})")

        if architectures is None:
            architectures = ["CaelisModel"]
        if auto_map is None:
            auto_map = {
                "AutoConfig": "configuration_caelis.CaelisConfig",
                "AutoModel": "modeling_caelis.CaelisModel",
            }

        super().__init__(
            architectures=architectures,
            auto_map=auto_map,
            **kwargs,
        )
        self.node_input_dim = int(node_input_dim)
        self.edge_input_dim = int(edge_input_dim)
        self.d_model = int(d_model)
        self.d_edge = int(d_edge)
        self.n_layers = int(n_layers)
        self.n_heads = int(n_heads)
        self.d_ff = int(d_ff)
        self.cayley_rank = int(cayley_rank)
        self.cayley_alpha = float(cayley_alpha)
        self.num_labels = int(num_labels)
        self.use_triangle_lift = bool(use_triangle_lift)
        self.use_geometric_cayley_menger = bool(use_geometric_cayley_menger)
        self.use_bidirectional_triangles = bool(use_bidirectional_triangles)
        self.use_existential_2hop_lift = bool(use_existential_2hop_lift)
        self.use_node_readout = bool(use_node_readout)
        self.norm_eps = float(norm_eps)
        self.logit_scale_init = float(logit_scale_init)
        self.cls_scale_init = float(cls_scale_init)
        self.dropout = float(dropout)


CaelisConfig.register_for_auto_class()
