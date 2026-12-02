import Mathlib

namespace SidonShift

def PositiveDifferencesUnique {n k : ℕ} (c : Fin n → Fin k) : Prop :=
  ∀ (a : Fin k) (x y u v : Fin n), c x = a → c y = a → c u = a → c v = a →
    y.val < x.val → v.val < u.val → x.val - y.val = u.val - v.val → x = u

def SidonColoring {n k : ℕ} (c : Fin n → Fin k) : Prop :=
  ∀ (a : Fin k) (x y u v : Fin n), c x = a → c y = a → c u = a → c v = a →
    x.val + y.val = u.val + v.val →
      (x = u ∧ y = v) ∨ (x = v ∧ y = u)

theorem sidon_iff_positiveDifferences {n k : ℕ} (c : Fin n → Fin k) :
    SidonColoring c ↔ PositiveDifferencesUnique c := by
  constructor
  · intro hs a x y u v hx hy hu hv hyx hvu hd
    have he := hs a x v u y hx hv hu hy (by omega)
    rcases he with ⟨h,_⟩ | ⟨h,_⟩
    · exact h
    · subst x; omega
  · intro hs a x y u v hx hy hu hv he
    rcases lt_trichotomy x.val u.val with h | h | h
    · have h' := hs a u x y v hu hx hy hv h (by omega) (by omega)
      right; subst u; exact ⟨Fin.ext (by omega), rfl⟩
    · exact Or.inl ⟨Fin.ext h, Fin.ext (by omega)⟩
    · have h' := hs a x u v y hx hu hv hy h (by omega) (by omega)
      right; subst x; exact ⟨rfl, Fin.ext (by omega)⟩

def table {n k m : ℕ} (c : Fin n → Fin k) (i : Fin m) (z : Fin (n+m)) : Option (Fin k) :=
  if h : i.val ≤ z.val ∧ z.val - i.val < n then some (c ⟨z.val - i.val, h.2⟩) else none

theorem table_support {n k m : ℕ} (c : Fin n → Fin k) (i : Fin m) (z : Fin (n+m)) :
    (table c i z).isSome = true ↔ i.val ≤ z.val ∧ z.val < i.val + n := by
  unfold table
  split <;> rename_i h
  · simp only [Option.isSome_some, true_iff]
    omega
  · simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
    omega

theorem table_eq_some {n k m : ℕ} (c : Fin n → Fin k) (i : Fin m) (z : Fin (n+m)) (a : Fin k) :
    table c i z = some a ↔ ∃ x : Fin n, z.val = i.val + x.val ∧ c x = a := by
  unfold table
  split <;> rename_i h
  · simp only [Option.some.injEq]
    constructor
    · intro he
      refine ⟨⟨_, h.2⟩, ?_, he⟩
      change z.val = i.val + (z.val - i.val)
      omega
    · rintro ⟨x,hx,ha⟩
      have hval : (⟨z.val-i.val,h.2⟩ : Fin n) = x := Fin.ext (by simp; omega)
      rwa [hval]
  · constructor
    · intro he; cases he
    · rintro ⟨x,hx,_⟩
      exfalso
      have := x.isLt
      apply h
      omega

private theorem sum_indicator {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p] :
    (∑ x : α, (if p x then 1 else 0 : ℕ)) = Fintype.card {x : α // p x} := by
  simp [Fintype.card_subtype]

private theorem supportCountOrdered {n k m : ℕ} (c : Fin n → Fin k) (i j : Fin m)
    (hij : i.val ≤ j.val) :
    (∑ z : Fin (n+m), (if (table c i z).isSome = true ∧ (table c j z).isSome = true
      then 1 else 0 : ℕ)) = n - (j.val-i.val) := by
  let P (z : Fin (n+m)) := (table c i z).isSome = true ∧ (table c j z).isSome = true
  have hp (z : Fin (n+m)) : P z ↔ j.val ≤ z.val ∧ z.val < i.val + n := by
    dsimp [P]
    rw [table_support, table_support]
    omega
  let e : {z : Fin (n+m) // P z} ≃ Fin (n - (j.val-i.val)) :=
    { toFun := fun z => ⟨z.val.val - j.val, by have := (hp z.val).mp z.property; omega⟩
      invFun := fun t =>
        ⟨⟨j.val+t.val, by have := j.isLt; have := t.isLt; omega⟩,
          (hp _).mpr (by dsimp; have := t.isLt; omega)⟩
      left_inv := by intro z; apply Subtype.ext; apply Fin.ext; have := (hp z.val).mp z.property; dsimp; omega
      right_inv := by intro t; apply Fin.ext; dsimp; omega }
  calc
    _ = Fintype.card {z : Fin (n+m) // P z} := sum_indicator P
    _ = Fintype.card (Fin (n - (j.val-i.val))) := Fintype.card_congr e
    _ = _ := Fintype.card_fin _

theorem supportOverlap {n k m : ℕ} (c : Fin n → Fin k) (i j : Fin m) :
    (∑ z : Fin (n+m), (if (table c i z).isSome = true ∧ (table c j z).isSome = true
      then 1 else 0 : ℕ)) = n - Nat.dist i.val j.val := by
  rcases le_total i.val j.val with h | h
  · simpa [Nat.dist, Nat.sub_eq_zero_of_le h] using supportCountOrdered c i j h
  · simpa [Nat.dist, Nat.sub_eq_zero_of_le h, and_comm] using supportCountOrdered c j i h

private theorem sameCountOrdered {n k m : ℕ} (c : Fin n → Fin k) (hs : PositiveDifferencesUnique c)
    (i j : Fin m) (hij : i.val < j.val) :
    (∑ z : Fin (n+m), (if (table c i z).isSome = true ∧ table c i z = table c j z
      then 1 else 0 : ℕ)) ≤ k := by
  let P (z : Fin (n+m)) := (table c i z).isSome = true ∧ table c i z = table c j z
  let color (z : {z : Fin (n+m) // P z}) := (table c i z.val).get z.property.1
  have wi (z : {z : Fin (n+m) // P z}) : table c i z.val = some (color z) :=
    (Option.some_get z.property.1).symm
  have wj (z : {z : Fin (n+m) // P z}) : table c j z.val = some (color z) :=
    z.property.2.symm.trans (wi z)
  have hi : Function.Injective color := by
    intro z w he
    obtain ⟨x,hx,hcx⟩ := (table_eq_some c i z.val _).mp (wi z)
    obtain ⟨y,hy,hcy⟩ := (table_eq_some c j z.val _).mp (wj z)
    obtain ⟨u,hu,hcu⟩ := (table_eq_some c i w.val _).mp (wi w)
    obtain ⟨v,hv,hcv⟩ := (table_eq_some c j w.val _).mp (wj w)
    have ee := hs (color z) x y u v hcx hcy (hcu.trans he.symm) (hcv.trans he.symm)
      (by omega) (by omega) (by omega)
    apply Subtype.ext
    apply Fin.ext
    rw [hx,hu,ee]
  calc
    _ = Fintype.card {z : Fin (n+m) // P z} := sum_indicator P
    _ ≤ Fintype.card (Fin k) := Fintype.card_le_of_injective _ hi
    _ = k := Fintype.card_fin _

private theorem same_symm {α : Type*} (x y : Option α) :
    (x.isSome = true ∧ x = y) ↔ (y.isSome = true ∧ y = x) := by
  constructor <;> rintro ⟨hs,rfl⟩ <;> exact ⟨hs,rfl⟩

theorem sameOverlap_le {n k m : ℕ} (c : Fin n → Fin k) (hs : PositiveDifferencesUnique c)
    (i j : Fin m) (hij : i ≠ j) :
    (∑ z : Fin (n+m), (if (table c i z).isSome = true ∧ table c i z = table c j z
      then 1 else 0 : ℕ)) ≤ k := by
  rcases lt_or_gt_of_ne hij with h | h
  · exact sameCountOrdered c hs i j h
  · simpa only [same_symm (table c j _) (table c i _)] using sameCountOrdered c hs j i h

theorem sameOverlap_self {n k m : ℕ} (c : Fin n → Fin k) (i : Fin m) :
    (∑ z : Fin (n+m), (if (table c i z).isSome = true ∧ table c i z = table c i z
      then 1 else 0 : ℕ)) = n := by
  simpa [Nat.dist] using supportOverlap c i i

end SidonShift
