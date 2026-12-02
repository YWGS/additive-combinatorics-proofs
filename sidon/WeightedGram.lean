import Mathlib

namespace WeightedGram

open Finset
variable {I X : Type*} [Fintype I] [Fintype X] {k : ℕ}

def both (T : I → X → Option (Fin k)) (i j : I) : ℕ :=
  ∑ x, if (T i x).isSome = true ∧ (T j x).isSome = true then 1 else 0

def same (T : I → X → Option (Fin k)) (i j : I) : ℕ :=
  ∑ x, if (T i x).isSome = true ∧ T i x = T j x then 1 else 0

private def present (a : Option (Fin k)) : ℕ := if a.isSome then 1 else 0
private def mark (a : Option (Fin k)) (b : Fin k) : ℕ := if a = some b then 1 else 0

private lemma mark_sum (a : Option (Fin k)) : ∑ b, mark a b = present a := by
  cases a <;> simp [mark, present]

private lemma pair_sum (a a' : Option (Fin k)) :
    ∑ b, mark a b * mark a' b = (if a.isSome = true ∧ a = a' then 1 else 0) := by
  cases a with
  | none => simp [mark]
  | some b =>
    cases a' with
    | none => simp [mark]
    | some c =>
      by_cases h : b = c
      · subst c; simp [mark, apply_ite]
      · simp [mark, apply_ite, h, eq_comm]

private lemma present_pair (a b : Option (Fin k)) :
    present a * present b = (if a.isSome = true ∧ b.isSome = true then 1 else 0) := by
  cases a <;> cases b <;> simp [present]

private lemma gram {Z : Type*} [Fintype Z] (w : I → ℕ) (f : I → Z → ℕ) :
    ∑ z, (∑ i, w i * f i z)^2 =
    ∑ i, ∑ j, w i * w j * ∑ z, f i z * f j z := by
  simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simp only [mul_assoc, mul_left_comm, mul_comm]

theorem collision_energy (T : I → X → Option (Fin k)) (w : I → ℕ) :
    (∑ i, ∑ j, w i * w j * both T i j) ≤
      k * ∑ i, ∑ j, w i * w j * same T i j := by
  let V (x : X) (b : Fin k) := ∑ i, w i * mark (T i x) b
  have hsum (x : X) : ∑ b, V x b = ∑ i, w i * present (T i x) := by
    dsimp only [V]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, mark_sum]
  have hc (x : X) : (∑ i, w i * present (T i x))^2 ≤ k * ∑ b, (V x b)^2 := by
    rw [← hsum]
    simpa using (sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin k))) (f := V x))
  have ha : (∑ x, (∑ i, w i * present (T i x))^2) =
      ∑ i, ∑ j, w i * w j * both T i j := by
    rw [gram]
    simp only [both, present_pair]
  have hb : (∑ x, ∑ b, (V x b)^2) =
      ∑ i, ∑ j, w i * w j * same T i j := by
    dsimp only [V]
    rw [Finset.sum_comm]
    simp_rw [gram]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp only [same, pair_sum]
  rw [← ha, ← hb, Finset.mul_sum]
  exact Finset.sum_le_sum (fun x _ => hc x)

end WeightedGram
