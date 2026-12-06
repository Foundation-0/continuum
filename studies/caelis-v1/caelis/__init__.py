# SPDX-License-Identifier: Apache-2.0
"""Caelis: 3-Body Cayley Triangle Hyperspherical Relational Architecture."""

from .configuration_caelis import CaelisConfig
from .modeling_caelis import (
    CaelisBlock,
    CaelisModel,
    CaelisOutput,
    CayleyTriangleEdgeUpdate,
    CayleyWoodburyR4,
    compute_cayley_triangle_invariants,
    lift_vector_set_to_relational,
    make_hadamard_matrix,
    safe_unit_norm,
)

__all__ = [
    "CaelisConfig",
    "CaelisModel",
    "CaelisOutput",
    "CaelisBlock",
    "CayleyTriangleEdgeUpdate",
    "CayleyWoodburyR4",
    "compute_cayley_triangle_invariants",
    "lift_vector_set_to_relational",
    "make_hadamard_matrix",
    "safe_unit_norm",
]
