import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R4_H2_R1
import Mathlib

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R4_H2_R1.H1 := by
  classical
  intro S f t q e ht hq hdvd hall
  let T := S.erase t
  have hST : S = insert t T := by
    dsimp [T]
    exact (Finset.insert_erase ht).symm
  have htf : t ∉ T := by
    dsimp [T]
    simp
  have hprod : (∏ r ∈ S, f r) = f t * ∏ r ∈ T, f r := by
    rw [hST, Finset.prod_insert htf]
  have hcop : Nat.Coprime q (∏ r ∈ T, f r) := by
    apply Nat.Coprime.prod_right
    intro r hr
    have hrS : r ∈ S := by
      rw [hST]
      exact Finset.mem_insert_of_mem hr
    have hrt : r ≠ t := by
      intro h
      subst r
      exact htf hr
    exact hq.coprime_iff_not_dvd.mpr (hall r hrS hrt)
  rw [hprod] at hdvd
  exact Nat.Coprime.dvd_of_dvd_mul_right (Nat.Coprime.pow_left e hcop) (by simpa [mul_comm] using hdvd)
