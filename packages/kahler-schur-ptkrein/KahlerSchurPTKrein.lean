-- SPDX-License-Identifier: MIT
/-
KahlerSchurPTKrein root module (pure Init Lean 4.36.0).
Re-exports:
  - KahlerSchurPTKrein.GaussInt
  - KahlerSchurPTKrein.KahlerSchur
  - KahlerSchurPTKrein.SingularAssociator
  - KahlerSchurPTKrein.CholeskyDD
  - KahlerSchurPTKrein.PTKrein
-/

import KahlerSchurPTKrein.GaussInt
import KahlerSchurPTKrein.KahlerSchur
import KahlerSchurPTKrein.SingularAssociator
import KahlerSchurPTKrein.CholeskyDD
import KahlerSchurPTKrein.PTKrein

namespace KahlerSchurPTKrein

def moduleVersion : String := "1.0.0"

end KahlerSchurPTKrein
