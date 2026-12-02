import ShiftOverlap
import WeightedGram
import WeightedNumerics

namespace SidonWeighted

theorem bounded_coincidences {n k m u : ℕ} (c : Fin n → Fin k)
    (hc : ∀ i j : Fin m, i ≠ j → WeightedGram.same (SidonShift.table c) i j ≤ u)
    (w : Fin m → ℕ) :
    (∑ i, ∑ j, w i * w j * (n - Nat.dist i.val j.val)) ≤
      k * ∑ i, ∑ j, w i * w j * (if i = j then n else u) := by
  let T := @SidonShift.table n k m c
  have hboth (i j : Fin m) : WeightedGram.both T i j = n - Nat.dist i.val j.val :=
    SidonShift.supportOverlap c i j
  have hsame (i j : Fin m) : WeightedGram.same T i j ≤ (if i = j then n else u) := by
    by_cases h : i = j
    · subst j
      rw [if_pos rfl]
      exact (SidonShift.sameOverlap_self c i).le
    · rw [if_neg h]
      exact hc i j h
  calc
    _ = ∑ i, ∑ j, w i * w j * WeightedGram.both T i j := by simp_rw [hboth]
    _ ≤ k * ∑ i, ∑ j, w i * w j * WeightedGram.same T i j := WeightedGram.collision_energy T w
    _ ≤ _ := Nat.mul_le_mul_left _ (Finset.sum_le_sum fun i _ =>
         Finset.sum_le_sum fun j _ => Nat.mul_le_mul_left _ (hsame i j))

theorem weighted_bound {n k m : ℕ} (c : Fin n → Fin k) (hs : SidonShift.SidonColoring c)
    (w : Fin m → ℕ) :
    (∑ i, ∑ j, w i * w j * (n - Nat.dist i.val j.val)) ≤
      k * ∑ i, ∑ j, w i * w j * (if i = j then n else k) :=
  bounded_coincidences c
    (fun i j hij => SidonShift.sameOverlap_le c ((SidonShift.sidon_iff_positiveDifferences c).mp hs) i j hij) w

theorem no_coloring_of_certificate {n k m : ℕ} (w : Fin m → ℕ)
    (h : k * (∑ i, ∑ j, w i * w j * (if i = j then n else k)) <
      ∑ i, ∑ j, w i * w j * (n - Nat.dist i.val j.val)) :
    ¬ ∃ c : Fin n → Fin k, SidonShift.SidonColoring c := by
  rintro ⟨c, hs⟩
  exact (not_lt_of_ge (weighted_bound c hs w)) h

theorem no_13_coloring : ¬ ∃ c : Fin 228 → Fin 13, SidonShift.SidonColoring c :=
  no_coloring_of_certificate (@SidonNumerics.weight 103) SidonNumerics.bound13

theorem no_14_coloring : ¬ ∃ c : Fin 262 → Fin 14, SidonShift.SidonColoring c :=
  no_coloring_of_certificate (@SidonNumerics.weight 111) SidonNumerics.bound14

theorem no_15_coloring : ¬ ∃ c : Fin 298 → Fin 15, SidonShift.SidonColoring c :=
  no_coloring_of_certificate (@SidonNumerics.weight 123) SidonNumerics.bound15

theorem no_17_coloring : ¬ ∃ c : Fin 376 → Fin 17, SidonShift.SidonColoring c :=
  no_coloring_of_certificate (@SidonNumerics.weight 157) SidonNumerics.bound17

theorem no_20_coloring : ¬ ∃ c : Fin 510 → Fin 20, SidonShift.SidonColoring c :=
  no_coloring_of_certificate (@SidonNumerics.weight 209) SidonNumerics.bound20

end SidonWeighted
