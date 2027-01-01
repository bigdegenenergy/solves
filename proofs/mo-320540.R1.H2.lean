import OMAReductions.R_mo_320540_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_320540_R1_H2
end OMA.P_mo_320540_R1_H2

theorem OMA.solution : OMA.R_mo_320540_R1.H2 := by
  intro L _ _ _ _ _ x hne
  exact False.elim (hne ⟨x⟩)
