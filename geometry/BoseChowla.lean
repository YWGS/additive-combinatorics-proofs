import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.GroupTheory.SpecificGroups.Cyclic

namespace BoseChowla
open Polynomial
open scoped Polynomial

private noncomputable def factors {K : Type*} [Field K] (s : Multiset K) : K[X] :=
  (s.map fun a => X - C a).prod

private theorem eval_factors {K E : Type*} [Field K] [Field E] [Algebra K E]
    (α : E) (s : Multiset K) :
    aeval α (factors s) = (s.map fun a => α - algebraMap K E a).prod := by
  induction s using Multiset.induction_on with
  | empty => simp [factors]
  | cons a s ih => simpa [factors] using congrArg (fun x => (α - algebraMap K E a) * x) ih

theorem factors_injective {K E : Type*} [Field K] [Field E] [Algebra K E]
    (α : E) (s t : Multiset K) (hlen : s.card = t.card)
    (hdeg : (minpoly K α).degree = (s.card : WithBot ℕ))
    (heq : (s.map fun a => α - algebraMap K E a).prod =
      (t.map fun a => α - algebraMap K E a).prod) : s = t := by
  have hm (u : Multiset K) : (factors u).Monic :=
    monic_multiset_prod_of_monic _ _ fun a _ => monic_X_sub_C a
  have hd (u : Multiset K) : (factors u).degree = u.card := by
    rw [degree_eq_natDegree (hm u).ne_zero]
    exact congrArg _ (natDegree_multiset_prod_X_sub_C_eq_card u)
  have hp : factors s = factors t := by
    apply eq_of_sub_eq_zero
    by_contra hn
    have hz : aeval α (factors s - factors t) = 0 := by
      rw [map_sub, eval_factors, eval_factors, heq, sub_self]
    have hle := minpoly.degree_le_of_ne_zero K α hn hz
    have hlt := degree_sub_lt (p := factors s) (q := factors t)
      (by rw [hd, hd, hlen]) (hm s).ne_zero ((hm s).leadingCoeff.trans (hm t).leadingCoeff.symm)
    rw [hd] at hlt
    exact (not_lt_of_ge (hdeg ▸ hle)) hlt
  simpa [factors, roots_multiset_prod_X_sub_C] using congrArg Polynomial.roots hp

def HasBh {K : Type*} (n h : ℕ) : Prop :=
  ∃ f : K ↪ ZMod n, ∀ s t : Multiset K, s.card = h → t.card = h →
    (s.map f).sum = (t.map f).sum → s = t

theorem of_extension (K E : Type*) [Field K] [Field E] [Algebra K E]
    [Finite K] [Finite E] [FiniteDimensional K E] (h : ℕ)
    (hd : Module.finrank K E = h) (hh : 2 ≤ h) :
    HasBh (K := K) (Nat.card E - 1) h := by
  classical
  obtain ⟨α, hα⟩ := Field.exists_primitive_element_of_finite_top K E
  have hdeg := (Field.primitive_element_iff_minpoly_degree_eq K α).mp hα
  rw [hd] at hdeg
  have hnon (a : K) : α - algebraMap K E a ≠ 0 := by
    intro hz
    have hz' := sub_eq_zero.mp hz
    rw [hz', minpoly.eq_X_sub_C, degree_X_sub_C] at hdeg
    have : (1 : ℕ) = h := by exact_mod_cast hdeg
    omega
  let u (a : K) : Eˣ := Units.mk0 _ (hnon a)
  let e := zmodCyclicMulEquiv (G := Eˣ) inferInstance
  let f (a : K) : ZMod (Nat.card Eˣ) := (e.symm (u a)).toAdd
  have inj : Function.Injective f := by
    intro a b hab
    have hu : u a = u b := e.symm.injective hab
    have he : α - algebraMap K E a = α - algebraMap K E b := congrArg Units.val hu
    exact (algebraMap K E).injective (sub_right_inj.mp he)
  have transProd (s : Multiset K) :
      (e (Multiplicative.ofAdd (s.map f).sum) : E) =
        (s.map fun a => α - algebraMap K E a).prod := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      simpa [f, u, Multiset.map_cons, Multiset.sum_cons, Multiset.prod_cons,
        ofAdd_add, map_mul] using congrArg (fun x => (α - algebraMap K E a) * x) ih
  rw [← Nat.card_units (α := E)]
  refine ⟨⟨f, inj⟩, ?_⟩
  intro s t hs ht he
  apply factors_injective α s t (hs.trans ht.symm) (hs ▸ hdeg)
  rw [← transProd, ← transProd]
  exact congrArg (fun z => (e (Multiplicative.ofAdd z) : E)) he

theorem prime_base (p h : ℕ) [Fact p.Prime] (hh : 2 ≤ h) :
    HasBh (K := ZMod p) (p ^ h - 1) h := by
  have hnez : h ≠ 0 := by omega
  simpa [GaloisField.card p h hnez] using
    of_extension (ZMod p) (GaloisField p h) h (GaloisField.finrank p hnez) hh

theorem reindex {K L : Type*} {n h : ℕ} (e : L ≃ K) (hB : HasBh (K := K) n h) :
    HasBh (K := L) n h := by
  obtain ⟨f, hf⟩ := hB
  refine ⟨e.toEmbedding.trans f, ?_⟩
  intro s t hs ht he
  have hst : s.map e = t.map e := by
    apply hf _ _ (by simpa using hs) (by simpa using ht)
    simpa [Multiset.map_map, Function.comp_def] using he
  simpa [Multiset.map_map, Function.comp_def] using congrArg (Multiset.map e.symm) hst

theorem prime_power (p k h : ℕ) [Fact p.Prime] (hk : 0 < k) (hh : 2 ≤ h) :
    HasBh (K := Fin (p ^ k)) ((p ^ k) ^ h - 1) h := by
  classical
  let F := ZMod p
  let E := GaloisField p (k * h)
  have kh0 : k * h ≠ 0 := Nat.mul_ne_zero hk.ne' (by omega)
  have hdim : Module.finrank F E = k * h := GaloisField.finrank p kh0
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := E ≃ₐ[F] E)
  rw [Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, hdim] at hg
  let H := Subgroup.zpowers (g ^ k)
  let K := IntermediateField.fixedField H
  have hH : Nat.card H = h := by
    change Nat.card (Subgroup.zpowers (g ^ k)) = h
    rw [Nat.card_zpowers, orderOf_pow_of_dvd hk.ne' (hg.symm ▸ dvd_mul_right k h), hg]
    exact Nat.mul_div_cancel_left h hk
  have hdegree : Module.finrank K E = h := by
    calc
      Module.finrank K E = Fintype.card H := IntermediateField.finrank_fixedField_eq_card H
      _ = Nat.card H := Nat.card_eq_fintype_card.symm
      _ = h := hH
  have hbase : Module.finrank F K = k := by
    have ht := Module.finrank_mul_finrank F K E
    rw [hdegree, hdim] at ht
    exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < h) ht
  have hcard : Nat.card K = p ^ k := by
    rw [Module.natCard_eq_pow_finrank (K := F), hbase]
    simp [F, Nat.card_eq_fintype_card]
  have hE : Nat.card E = (p ^ k) ^ h := by
    rw [← pow_mul]
    exact GaloisField.card p (k * h) kh0
  letI := Fintype.ofFinite K
  let e : Fin (p ^ k) ≃ K := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, hcard])
  exact reindex e (hE ▸ of_extension K E h hdegree hh)

theorem exists_set (p k h : ℕ) [Fact p.Prime] (hk : 0 < k) (hh : 2 ≤ h) :
    ∃ S : Set (ZMod ((p ^ k) ^ h - 1)), Nat.card S = p ^ k ∧
      ∀ s t : Multiset S, s.card = h → t.card = h →
        (s.map Subtype.val).sum = (t.map Subtype.val).sum → s = t := by
  obtain ⟨f, hf⟩ := prime_power p k h hk hh
  let e := Equiv.ofInjective f f.injective
  refine ⟨Set.range f, ?_, ?_⟩
  · simpa using (Nat.card_congr e).symm
  · intro s t hs ht he
    have back (a : Set.range f) : f (e.symm a) = a.val := by
      exact congrArg Subtype.val (e.apply_symm_apply a)
    have hst : s.map e.symm = t.map e.symm := by
      apply hf _ _ (by simpa using hs) (by simpa using ht)
      simpa [Multiset.map_map, Function.comp_def, back] using he
    simpa [Multiset.map_map, Function.comp_def] using congrArg (Multiset.map e) hst

end BoseChowla
