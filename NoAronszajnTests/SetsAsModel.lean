module

public import Mathlib.SetTheory.ZFC.Ordinal
public import NoAronszajn.Statement

/-!
# The universe of sets is a model in the sense of the statement

Mathlib's type `ZFSet` of well-founded sets, with its membership relation, satisfies every axiom of
`NoAronszajn.ZFC` (`zfc_zfset`), and in it ordered pairs, functions and ordinals in the sense of the
statement are those of Mathlib. So the notions of the statement can be tested in the real universe
of sets.
-/

@[expose] public section

open Cardinal FirstOrder Ordinal
universe u

namespace NoAronszajnTests

open NoAronszajn

/-- The membership relation on `ZFSet`. -/
abbrev Mem : ZFSet.{u} → ZFSet.{u} → Prop := fun x y ↦ x ∈ y

/-- Mathlib's universe of sets satisfies every axiom of `NoAronszajn.ZFC`. -/
theorem zfc_zfset : ZFC Mem.{u} where
  extensionality x y h := ZFSet.ext h
  foundation x hx := by
    obtain ⟨y, hy, h⟩ := ZFSet.regularity x (by
      rintro rfl; obtain ⟨y, hy⟩ := hx; exact ZFSet.notMem_empty _ hy)
    refine ⟨y, hy, fun z hz hzx ↦ ?_⟩
    have : z ∈ x ∩ y := ZFSet.mem_inter.2 ⟨hzx, hz⟩
    rw [h] at this; exact ZFSet.notMem_empty _ this
  pairing x y := ⟨{x, y}, fun u ↦ ZFSet.mem_pair⟩
  union x := ⟨ZFSet.sUnion x, fun u ↦ ZFSet.mem_sUnion⟩
  powerset x := ⟨ZFSet.powerset x, fun u ↦ by
    show u ∈ ZFSet.powerset x ↔ _
    rw [ZFSet.mem_powerset, ZFSet.subset_def]⟩
  infinity := ⟨ZFSet.omega, ⟨∅, ZFSet.omega_zero, fun z ↦ ZFSet.notMem_empty z⟩, fun y hy ↦
    ⟨insert y y, ZFSet.omega_succ hy, fun z ↦ by
      show z ∈ insert y y ↔ _
      rw [ZFSet.mem_insert_iff, or_comm]⟩⟩
  separation n φ p x := ⟨ZFSet.sep (fun u ↦ φ.Holds Mem (Fin.snoc (α := fun _ ↦ ZFSet) p u)) x,
    fun u ↦ ZFSet.mem_sep⟩
  replacement n φ p x h := by
    classical
    choose! g hg using h
    refine ⟨ZFSet.range (fun u : Shrink x ↦ g ((equivShrink x).symm u)), fun v ↦ ?_⟩
    show v ∈ ZFSet.range _ ↔ _
    rw [ZFSet.mem_range]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨_, ((equivShrink x).symm i).2, (hg _ ((equivShrink x).symm i).2).1⟩
    · rintro ⟨w, hw, hv⟩
      exact ⟨equivShrink x ⟨w, hw⟩, by simpa using ((hg w hw).2 v hv).symm⟩
  choice x h1 h2 := by
    classical
    choose! g hg using h1
    refine ⟨ZFSet.range (fun u : Shrink x ↦ g ((equivShrink x).symm u)), fun y hy ↦
      ⟨g y, ⟨ZFSet.mem_range.2 ⟨equivShrink x ⟨y, hy⟩, by simp⟩, hg y hy⟩, ?_⟩⟩
    rintro v ⟨hv, hvy⟩
    obtain ⟨i, rfl⟩ := ZFSet.mem_range.1 hv
    have hi := ((equivShrink x).symm i).2
    have := h2 _ y hi hy ⟨_, hg _ hi, hvy⟩
    simp only [this]

theorem isPair_iff (p a b : ZFSet.{u}) : IsPair Mem p a b ↔ p = ZFSet.pair a b := by
  have h1 : ∀ v c : ZFSet.{u}, (∀ z, Mem z v ↔ z = c) ↔ v = {c} := fun v c ↦
    ⟨fun h ↦ ZFSet.ext fun z ↦ by rw [ZFSet.mem_singleton]; exact h z,
     fun h z ↦ by subst h; exact ZFSet.mem_singleton⟩
  have h2 : ∀ v c d : ZFSet.{u}, (∀ z, Mem z v ↔ z = c ∨ z = d) ↔ v = {c, d} := fun v c d ↦
    ⟨fun h ↦ ZFSet.ext fun z ↦ by rw [ZFSet.mem_pair]; exact h z,
     fun h z ↦ by subst h; exact ZFSet.mem_pair⟩
  unfold IsPair
  simp only [h1, h2]
  rfl

theorem rel_iff (r a b : ZFSet.{u}) : Rel Mem r a b ↔ ZFSet.pair a b ∈ r := by
  simp [Rel, isPair_iff]

theorem isFunction_iff (f a b : ZFSet.{u}) : IsFunction Mem f a b ↔ ZFSet.IsFunc a b f := by
  simp only [IsFunction, rel_iff, isPair_iff, ZFSet.IsFunc, ZFSet.subset_def, ZFSet.mem_prod]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun p hp ↦ by obtain ⟨x, y, hx, hy, e⟩ := h1 p hp; exact ⟨x, hx, y, hy, e⟩, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun p hp ↦ by obtain ⟨x, hx, y, hy, e⟩ := h1 hp; exact ⟨x, y, hx, hy, e⟩, h2⟩

theorem isOrdinal_iff (a : ZFSet.{u}) : IsOrdinal Mem a ↔ a.IsOrdinal := by
  rw [ZFSet.isOrdinal_iff_forall_mem_isTransitive]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun x hx y hy ↦ h1 x hx y hy, fun x hx z hz y hy ↦ h2 x hx z hz y hy⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun x hx y hy ↦ h1 x hx hy, fun x hx z hz y hy ↦ h2 x hx z hz hy⟩

theorem isOrdinal_iff' (a : ZFSet.{u}) : IsOrdinal Mem a ↔ ∃ o : Ordinal.{u}, o.toZFSet = a := by
  rw [isOrdinal_iff, ZFSet.isOrdinal_iff_mem_range_toZFSet]; rfl

end NoAronszajnTests
