import OMAReductions.R_mo_144412_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_144412_R1_H2
end OMA.P_mo_144412_R1_H2

theorem OMA.solution : OMA.R_mo_144412_R1.H2 := by
  intro G _inst hne _ _
  exact False.elim (hne ⟨1⟩)
