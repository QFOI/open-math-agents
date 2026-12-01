import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R5_H3_R2_H2_R1
import Mathlib

open scoped BigOperators

private lemma tail_bound (S : Finset ℕ) (e : ℕ → ℕ) (m : ℕ)
    (h : ∀ p ∈ S, m < p ∧ 2 ≤ e p) :
    m * (∏ p ∈ S, (1 + p ^ e p)) ≤ (m + 1) * ∏ p ∈ S, p ^ e p := by
  induction S using Finset.induction_on_min generalizing m with
  | empty => simp
  | insert p S hmin ih =>
    obtain ⟨hmp, he⟩ := h p (Finset.mem_insert_self ..)
    have hp : p ∉ S := fun hs => (lt_irrefl p) (hmin p hs)
    have ht := ih p (fun q hq => ⟨hmin q hq, (h q (Finset.mem_insert_of_mem hq)).2⟩)
    have hx := Nat.pow_le_pow_right (by omega : 0 < p) he
    have localBound : m * (1 + p ^ e p) * (p + 1) ≤ (m + 1) * p ^ e p * p := by
      nlinarith only [hx, Nat.mul_le_mul_right (p + 1) (show m + 1 ≤ p by omega),
        Nat.mul_le_mul_right (p ^ e p) (show m + 1 ≤ p by omega)]
    rw [Finset.prod_insert hp, Finset.prod_insert hp]
    apply Nat.le_of_mul_le_mul_right (c := p) _ (by omega)
    calc
      _ = (m * (1 + p ^ e p)) * (p * ∏ q ∈ S, (1 + q ^ e q)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ ht
      _ = (m * (1 + p ^ e p) * (p + 1)) * ∏ q ∈ S, q ^ e q := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ localBound
      _ = _ := by ring

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H3_R2_H2_R1.H1 := by
  change ∀ (S : Finset ℕ) (e : ℕ → ℕ),
    (∀ p ∈ S, 5 ≤ p ∧ 2 ≤ e p) →
      (∏ p ∈ S, (1 + 1 / (p : ℚ) ^ e p)) ≤ 5 / 4
  intro S e hS
  have hN := tail_bound S e 4 (by
    intro p hp
    exact ⟨by have hp5 := (hS p hp).1; omega, (hS p hp).2⟩)
  let A : ℚ := ∏ p ∈ S, (1 + (p : ℚ) ^ e p)
  let D : ℚ := ∏ p ∈ S, (p : ℚ) ^ e p
  have hQ : (4 : ℚ) * A ≤ 5 * D := by
    dsimp [A, D]
    exact_mod_cast hN
  have hD : 0 < D := by
    dsimp [D]
    apply Finset.prod_pos
    intro p hp
    have hp5 : 5 ≤ p := (hS p hp).1
    positivity
  have hratio : (∏ p ∈ S, (1 + 1 / (p : ℚ) ^ e p)) = A / D := by
    dsimp [A, D]
    rw [← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have hp5 : 5 ≤ p := (hS p hp).1
    have hp0 : (p : ℚ) ≠ 0 := by positivity
    field_simp [hp0]
    ring
  have hmain : (4 : ℚ) * (∏ p ∈ S, (1 + 1 / (p : ℚ) ^ e p)) ≤ 5 := by
    rw [hratio]
    calc
      (4 : ℚ) * (A / D) = (4 * A) * (1 / D) := by ring
      _ ≤ (5 * D) * (1 / D) := mul_le_mul_of_nonneg_right hQ (by positivity)
      _ = 5 := by field_simp [hD.ne']
  nlinarith only [hmain]
