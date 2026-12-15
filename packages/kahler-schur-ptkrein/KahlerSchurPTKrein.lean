/-
Copyright (c) 2026 Ahraz Arifuddin.
Released under Apache 2.0 license.

KahlerSchurPTKrein root module (pure Init Lean 4.36.0).
-/
module

public import KahlerSchurPTKrein.Defs
public import KahlerSchurPTKrein.GaussInt
public import KahlerSchurPTKrein.KahlerSchur
public import KahlerSchurPTKrein.SingularAssociator
public import KahlerSchurPTKrein.CholeskyDD
public import KahlerSchurPTKrein.PTKrein
public import KahlerSchurPTKrein.Bridge

@[expose] public section

namespace KahlerSchurPTKrein

def moduleVersion : String := "1.0.0"

end KahlerSchurPTKrein

end
