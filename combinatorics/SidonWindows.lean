import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Zify

namespace SidonWindows
open Finset
open scoped BigOperators

def IsSidonColoring {k : ℕ} (n : ℕ) (f : ℕ → Fin k) : Prop :=
  ∀ a b c d : ℕ, a < n → b < n → c < n → d < n → a ≠ b →
    a + d = b + c → f a = f b → f a = f c → f a = f d → a = c

def window (n t s : ℕ) : Finset ℕ := Ico (s+1-t) (min n (s+1))

def windowSize (n t s : ℕ) : ℕ := min n (s+1) - (s+1-t)

def fiber {k : ℕ} (A : Finset ℕ) (f : ℕ → Fin k) (c : Fin k) := A.filter (fun x => f x = c)

def minPairs (l k : ℕ) : ℕ :=
  let q := l / k
  2*q*l-k*(q*(q+1))

private theorem tangent (z q : ℕ) : 2*q*z ≤ z*z-z + q*(q+1) := by
  have zz : z ≤ z*z := by cases z <;> nlinarith
  zify [zz]
  by_cases h : (z : ℤ) ≤ q
  · nlinarith [mul_nonneg_of_nonpos_of_nonpos (show (z:ℤ)-q ≤ 0 by omega)
        (show (z:ℤ)-q-1 ≤ 0 by omega)]
  · nlinarith [mul_nonneg (show 0 ≤ (z:ℤ)-q by omega) (show 0 ≤ (z:ℤ)-q-1 by omega)]

private theorem localBound {k : ℕ} (A : Finset ℕ) (f : ℕ → Fin k) :
    minPairs A.card k ≤ ∑ c : Fin k, ((fiber A f c).offDiag).card := by
  let q := A.card / k
  have total : A.card = ∑ c : Fin k, (fiber A f c).card :=
    card_eq_sum_card_fiberwise (f := f) (fun _ _ => Finset.mem_univ _)
  have h := sum_le_sum (s := (univ : Finset (Fin k))) (fun c _ => tangent (fiber A f c).card q)
  simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← offDiag_card] at h
  rw [← mul_sum, ← total] at h
  exact Nat.sub_le_of_le_add h

private def triples {k : ℕ} (n t : ℕ) (f : ℕ → Fin k) :
    Finset ((_ : ℕ) × (_ : Fin k) × (ℕ × ℕ)) :=
  (range (n+t)).sigma fun s => univ.sigma fun c => (fiber (window n t s) f c).offDiag

private theorem mem_triples {k : ℕ} {n t s a b : ℕ} {f : ℕ → Fin k} {c : Fin k} :
    (⟨s, ⟨c, (a,b)⟩⟩ : (_ : ℕ) × (_ : Fin k) × (ℕ × ℕ)) ∈ triples n t f ↔
    s < n+t ∧ ((s+1-t ≤ a ∧ a < min n (s+1)) ∧ f a = c) ∧
    ((s+1-t ≤ b ∧ b < min n (s+1)) ∧ f b = c) ∧ a ≠ b := by
  simp [triples, fiber, window, Finset.mem_offDiag, and_assoc]

private theorem tripleUpper {n k t : ℕ} {f : ℕ → Fin k} (hf : IsSidonColoring n f) :
    (triples n t f).card ≤ (t*t-t)*k := by
  let code : ((_ : ℕ) × (_ : Fin k) × (ℕ × ℕ)) → ((ℕ × ℕ) × Fin k) :=
    fun ⟨s, c, a, b⟩ => ((s-a,s-b),c)
  have upper : (triples n t f).card ≤
      (((range t).offDiag) ×ˢ (univ : Finset (Fin k))).card := by
    apply card_le_card_of_injOn code
    · rintro ⟨s,c,a,b⟩ h
      rcases mem_triples.mp h with ⟨_, ⟨⟨ha,ha'⟩,_⟩, ⟨⟨hb,hb'⟩,_⟩, hab⟩
      simp only [lt_min_iff] at ha' hb'
      simp only [code, mem_product, mem_offDiag, mem_range, mem_univ, and_true]
      omega
    · rintro ⟨s,c,a,b⟩ hs ⟨u,e,v,w⟩ hu heq
      rcases mem_triples.mp hs with ⟨_, ⟨⟨ha,ha'⟩,hca⟩, ⟨⟨hb,hb'⟩,hcb⟩, hab⟩
      rcases mem_triples.mp hu with ⟨_, ⟨⟨hv,hv'⟩,hcv⟩, ⟨⟨hw,hw'⟩,hcw⟩, _⟩
      simp only [lt_min_iff] at ha' hb' hv' hw'
      change ((s-a,s-b),c) = ((u-v,u-w),e) at heq
      simp only [Prod.mk.injEq] at heq
      obtain ⟨⟨hx,hy⟩,rfl⟩ := heq
      have hav : a=v := hf a b v w ha'.1 hb'.1 hv'.1 hw'.1 hab
        (by omega) (hca.trans hcb.symm) (hca.trans hcv.symm) (hca.trans hcw.symm)
      have hsu : s=u := by omega
      have hbw : b=w := by omega
      subst v; subst u; subst w; rfl
  simpa [offDiag_card] using upper

theorem slidingWindow {n k t : ℕ} {f : ℕ → Fin k} (hf : IsSidonColoring n f) :
    ∑ s ∈ range (n+t), minPairs (windowSize n t s) k ≤ (t*t-t)*k := by
  have hh : ∑ s ∈ range (n+t), minPairs (windowSize n t s) k ≤ (triples n t f).card := by
    simp only [triples, card_sigma]
    apply sum_le_sum
    intro s _
    simpa [window, windowSize] using localBound (window n t s) f
  exact hh.trans (tripleUpper hf)

def upperBound (n k : ℕ) := ¬ ∃ f : ℕ → Fin k, IsSidonColoring n f

theorem from_window (n k t : ℕ)
    (h : (t*t-t)*k < ∑ s ∈ range (n+t), minPairs (windowSize n t s) k) :
    upperBound n k := by
  rintro ⟨f, hf⟩
  exact (Nat.not_lt_of_ge (slidingWindow (t := t) hf)) h

def HasSidonPartition (n k : ℕ) : Prop :=
  ∃ f : Fin n → Fin k, ∀ a b c d : Fin n, f a = f b → f a = f c → f a = f d →
    a.val+b.val=c.val+d.val → ((a=c ∧ b=d) ∨ (a=d ∧ b=c))

theorem no_partition {n k : ℕ} (hk : 0 < k) (h : upperBound n k) : ¬ HasSidonPartition n k := by
  rintro ⟨f, hs⟩
  let g (x : ℕ) : Fin k := if hx : x < n then f ⟨x,hx⟩ else ⟨0,hk⟩
  apply h
  refine ⟨g, ?_⟩
  intro a b c d ha hb hc hd hab hsum hf1 hf2 hf3
  simp only [g, dif_pos ha, dif_pos hb, dif_pos hc, dif_pos hd] at hf1 hf2 hf3
  have heq := hs ⟨a,ha⟩ ⟨d,hd⟩ ⟨b,hb⟩ ⟨c,hc⟩ hf3 hf1 hf2 hsum
  rcases heq with heq | heq
  · exact (hab (congrArg Fin.val heq.1)).elim
  · exact congrArg Fin.val heq.1

set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem sidon13 : ¬ HasSidonPartition 229 13 :=
  no_partition (by decide) (from_window 229 13 83 (by decide))
theorem sidon14 : ¬ HasSidonPartition 263 14 :=
  no_partition (by decide) (from_window 263 14 90 (by decide))
theorem sidon15 : ¬ HasSidonPartition 299 15 :=
  no_partition (by decide) (from_window 299 15 110 (by decide))
theorem sidon17 : ¬ HasSidonPartition 378 17 :=
  no_partition (by decide) (from_window 378 17 125 (by decide))
theorem sidon20 : ¬ HasSidonPartition 513 20 :=
  no_partition (by decide) (from_window 513 20 166 (by decide))
end SidonWindows
