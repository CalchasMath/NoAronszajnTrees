module

public import NoAronszajnTests.SetsAsModel

/-!
# Cardinals in the universe of sets

In `ZFSet` the notions of the statement are Mathlib's: injective functions between sets compare
their cardinalities (`injects_iff`), and limit ordinals, ω, ω₁, cardinals and regular cardinals are
the usual ones (`isLimit_iff`, `isOmega_iff`, `isOmega1_iff`, `isCardinal_iff`, `isRegular_iff`).
-/

@[expose] public section

open Cardinal FirstOrder Ordinal Order
universe u

namespace NoAronszajnTests

open NoAronszajn

/-- The graph of a function on a set, as a set of ordered pairs. -/
noncomputable def graph (a : ZFSet.{u}) (g : a → ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.range (fun u : Shrink.{u} a ↦ ZFSet.pair ((equivShrink a).symm u)
      (g ((equivShrink a).symm u)))

theorem mem_graph {a : ZFSet.{u}} {g : a → ZFSet.{u}} {p : ZFSet.{u}} :
    p ∈ graph a g ↔ ∃ x : a, p = ZFSet.pair x (g x) := by
  unfold graph
  rw [ZFSet.mem_range]
  constructor
  · rintro ⟨u, rfl⟩; exact ⟨_, rfl⟩
  · rintro ⟨x, rfl⟩; exact ⟨equivShrink a x, by simp⟩

theorem pair_mem_graph {a : ZFSet.{u}} {g : a → ZFSet.{u}} {x y : ZFSet.{u}} :
    ZFSet.pair x y ∈ graph a g ↔ ∃ h : x ∈ a, y = g ⟨x, h⟩ := by
  rw [mem_graph]
  constructor
  · rintro ⟨⟨x', h⟩, e⟩
    obtain ⟨e1, e2⟩ := ZFSet.pair_inj.1 e
    subst e1
    exact ⟨h, e2⟩
  · rintro ⟨h, rfl⟩; exact ⟨⟨x, h⟩, rfl⟩

theorem rel_graph {a : ZFSet.{u}} {g : a → ZFSet.{u}} {x y : ZFSet.{u}} :
    Rel Mem (graph a g) x y ↔ ∃ h : x ∈ a, y = g ⟨x, h⟩ := by
  rw [rel_iff, pair_mem_graph]

theorem isFunction_graph {a b : ZFSet.{u}} {g : a → ZFSet.{u}} (hg : ∀ x, g x ∈ b) :
    IsFunction Mem (graph a g) a b := by
  refine ⟨fun p hp ↦ ?_, fun x hx ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := mem_graph.1 hp
    exact ⟨x, g x, x.2, hg x, (isPair_iff _ _ _).2 rfl⟩
  · refine ⟨g ⟨x, hx⟩, rel_graph.2 ⟨hx, rfl⟩, fun y hy ↦ ?_⟩
    obtain ⟨_, h⟩ := rel_graph.1 hy
    exact h

/-- A function in the sense of the statement is given by a function in the sense of Lean. -/
theorem exists_fun {f a b : ZFSet.{u}} (hf : IsFunction Mem f a b) :
    ∃ g : a → b, ∀ x y, Rel Mem f x y ↔ ∃ h : x ∈ a, y = g ⟨x, h⟩ := by
  classical
  choose g hg using hf.2
  have key : ∀ x y, Rel Mem f x y → x ∈ a ∧ y ∈ b := by
    rintro x y ⟨p, hp, hpf⟩
    obtain ⟨x', y', hx', hy', hp'⟩ := hf.1 p hpf
    rw [isPair_iff] at hp hp'
    obtain ⟨e1, e2⟩ := ZFSet.pair_inj.1 (hp.symm.trans hp')
    subst e1; subst e2
    exact ⟨hx', hy'⟩
  refine ⟨fun x ↦ ⟨g x.1 x.2, (key _ _ (hg x.1 x.2).1).2⟩, fun x y ↦ ⟨fun h ↦ ?_, ?_⟩⟩
  · exact ⟨(key _ _ h).1, (hg _ (key _ _ h).1).2 _ h⟩
  · rintro ⟨h, rfl⟩; exact (hg x h).1

theorem injects_iff (a b : ZFSet.{u}) : Injects Mem a b ↔ a.card ≤ b.card := by
  rw [← Cardinal.lift_le.{u+1}, ← ZFSet.cardinalMk_coe_sort, ← ZFSet.cardinalMk_coe_sort]
  constructor
  · rintro ⟨f, hf, hinj⟩
    obtain ⟨g, hg⟩ := exists_fun hf
    refine Cardinal.mk_le_of_injective (f := g) (fun x y h ↦ ?_)
    exact Subtype.ext (hinj x y (g x) ((hg _ _).2 ⟨x.2, rfl⟩) ((hg _ _).2 ⟨y.2, by rw [h]⟩))
  · rintro ⟨g⟩
    refine ⟨graph a (fun x ↦ g x), isFunction_graph (fun x ↦ (g x).2), fun x y z hx hy ↦ ?_⟩
    obtain ⟨h1, e1⟩ := rel_graph.1 hx
    obtain ⟨h2, e2⟩ := rel_graph.1 hy
    have := g.injective (Subtype.ext (e1.symm.trans e2))
    exact congrArg Subtype.val this

theorem isLimit_iff (o : Ordinal.{u}) : IsLimit Mem o.toZFSet ↔ IsSuccLimit o := by
  rw [Ordinal.isSuccLimit_iff]
  constructor
  · rintro ⟨_, ⟨x, hx⟩, h⟩
    refine ⟨?_, isSuccPrelimit_of_succ_lt fun a ha ↦ ?_⟩
    · rintro rfl
      obtain ⟨b, hb, rfl⟩ := mem_toZFSet_iff.1 hx
      exact absurd hb (not_lt_zero)
    · obtain ⟨y, hy, hay⟩ := h a.toZFSet (toZFSet_mem_toZFSet_iff.2 ha)
      obtain ⟨b, hb, rfl⟩ := mem_toZFSet_iff.1 hy
      exact (succ_le_of_lt (toZFSet_mem_toZFSet_iff.1 hay)).trans_lt hb
  · rintro ⟨h0, h⟩
    refine ⟨(isOrdinal_iff' _).2 ⟨o, rfl⟩, ⟨(0 : Ordinal).toZFSet, ?_⟩, fun x hx ↦ ?_⟩
    · exact toZFSet_mem_toZFSet_iff.2 (pos_iff_ne_zero.2 h0)
    · obtain ⟨b, hb, rfl⟩ := mem_toZFSet_iff.1 hx
      exact ⟨(succ b).toZFSet, toZFSet_mem_toZFSet_iff.2 (h.succ_lt hb),
        toZFSet_mem_toZFSet_iff.2 (lt_succ b)⟩

theorem isOmega_iff (w : ZFSet.{u}) : IsOmega Mem w ↔ w = (ω : Ordinal.{u}).toZFSet := by
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨o, rfl⟩ := (isOrdinal_iff' w).1 h1.1
    have h := omega0_le_of_isSuccLimit ((isLimit_iff o).1 h1)
    rcases h.lt_or_eq with h | h
    · exact absurd ((isLimit_iff _).2 isSuccLimit_omega0) (h2 _ (toZFSet_mem_toZFSet_iff.2 h))
    · rw [h]
  · rintro rfl
    refine ⟨(isLimit_iff _).2 isSuccLimit_omega0, fun x hx hl ↦ ?_⟩
    obtain ⟨b, hb, rfl⟩ := mem_toZFSet_iff.1 hx
    exact (omega0_le_of_isSuccLimit ((isLimit_iff b).1 hl)).not_gt hb

theorem isOmega1_iff (a : ZFSet.{u}) : IsOmega1 Mem a ↔ a = (ω_ 1 : Ordinal.{u}).toZFSet := by
  constructor
  · rintro ⟨h1, w, hw, h2, h3⟩
    obtain ⟨o, rfl⟩ := (isOrdinal_iff' a).1 h1
    rw [isOmega_iff] at hw; subst hw
    rw [injects_iff, card_toZFSet, card_toZFSet, card_omega0, not_le] at h2
    have h4 : (ω_ 1 : Ordinal.{u}) ≤ o := by
      rw [← ord_aleph, ord_le, ← succ_aleph0]; exact succ_le_of_lt h2
    rcases h4.lt_or_eq with h | h
    · have := h3 _ (toZFSet_mem_toZFSet_iff.2 h)
      rw [injects_iff, card_toZFSet, card_toZFSet, card_omega0, card_omega] at this
      exact absurd this (not_le.2 aleph0_lt_aleph_one)
    · rw [h]
  · rintro rfl
    refine ⟨(isOrdinal_iff' _).2 ⟨_, rfl⟩, _, (isOmega_iff _).2 rfl, ?_, fun x hx ↦ ?_⟩
    · rw [injects_iff, card_toZFSet, card_toZFSet, card_omega0, card_omega, not_le]
      exact aleph0_lt_aleph_one
    · obtain ⟨b, hb, rfl⟩ := mem_toZFSet_iff.1 hx
      rw [injects_iff, card_toZFSet, card_toZFSet, card_omega0]
      rw [← ord_aleph, lt_ord, ← succ_aleph0] at hb
      exact le_of_lt_succ hb

theorem isCardinal_iff (k : ZFSet.{u}) :
    IsCardinal Mem k ↔ ∃ c : Cardinal.{u}, k = c.ord.toZFSet := by
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨o, rfl⟩ := (isOrdinal_iff' k).1 h1
    refine ⟨o.card, ?_⟩
    rcases (ord_card_le o).lt_or_eq with h | h
    · refine absurd ?_ (h2 _ (toZFSet_mem_toZFSet_iff.2 h))
      rw [injects_iff, card_toZFSet, card_toZFSet, card_ord]
    · rw [h]
  · rintro ⟨c, rfl⟩
    refine ⟨(isOrdinal_iff' _).2 ⟨_, rfl⟩, fun a ha ↦ ?_⟩
    obtain ⟨b, hb, rfl⟩ := mem_toZFSet_iff.1 ha
    rw [injects_iff, card_toZFSet, card_toZFSet, card_ord, not_le]
    exact lt_ord.1 hb

theorem isRegular_iff (k : ZFSet.{u}) :
    IsRegular Mem k ↔ ∃ c : Cardinal.{u}, c.IsRegular ∧ k = c.ord.toZFSet := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨c, rfl⟩ := (isCardinal_iff k).1 h1
    have hl := (isLimit_iff _).1 h2
    have hc0 : ℵ₀ ≤ c := by
      have := omega0_le_of_isSuccLimit hl
      rwa [← ord_aleph0, ord_le_ord] at this
    refine ⟨c, ⟨hc0, ?_⟩, rfl⟩
    by_contra hcof
    rw [not_le] at hcof
    obtain ⟨S, hS, hSc⟩ := Order.exists_cof_eq c.ord.ToType
    rw [cof_toType] at hSc
    have hlt : c.ord.cof.ord < c.ord := ord_lt_ord.2 hcof
    -- a surjection from the elements of the smaller ordinal onto S
    have hcard : #(c.ord.cof.ord.toZFSet) = Cardinal.lift.{u+1} #S := by
      rw [ZFSet.cardinalMk_coe_sort, card_toZFSet, card_ord, hSc]
    obtain ⟨e⟩ : Nonempty (c.ord.cof.ord.toZFSet ≃ S) := by
      apply Cardinal.lift_mk_eq'.1
      rw [hcard]; simp
    let g : c.ord.cof.ord.toZFSet → ZFSet.{u} := fun x ↦ (ToType.mk.symm (e x).1).1.toZFSet
    obtain ⟨b, hb, hbound⟩ := h3 _ (graph _ g) (toZFSet_mem_toZFSet_iff.2 hlt)
      (isFunction_graph (fun x ↦ toZFSet_mem_toZFSet_iff.2 (ToType.mk.symm (e x).1).2))
    obtain ⟨β, hβ, rfl⟩ := mem_toZFSet_iff.1 hb
    obtain ⟨s, hs, hle⟩ := hS (ToType.mk ⟨β, hβ⟩)
    have h5 := hbound (e.symm ⟨s, hs⟩) _ (rel_graph.2 ⟨(e.symm ⟨s, hs⟩).2, rfl⟩)
    have h6 : (ToType.mk.symm s).1 < β := by
      have : g ⟨(e.symm ⟨s, hs⟩).1, (e.symm ⟨s, hs⟩).2⟩ ∈ β.toZFSet := h5
      simpa [g] using this
    have h7 : (⟨β, hβ⟩ : Set.Iio c.ord) ≤ ToType.mk.symm s := by
      rw [← OrderIso.le_symm_apply] at *
      simpa using hle
    exact absurd h6 (not_lt.2 h7)
  · rintro ⟨c, hc, rfl⟩
    refine ⟨(isCardinal_iff _).2 ⟨c, rfl⟩, (isLimit_iff _).2 (isSuccLimit_ord hc.aleph0_le), ?_⟩
    intro a f ha hf
    obtain ⟨α, hα, rfl⟩ := mem_toZFSet_iff.1 ha
    obtain ⟨g, hg⟩ := exists_fun hf
    -- ranks of the values
    let r : Shrink.{u} (α.toZFSet) → Ordinal.{u} := fun u ↦ (g ((equivShrink _).symm u)).1.rank
    have hr : ∀ i, r i < c.ord := by
      intro i
      obtain ⟨b, hb, hb'⟩ := mem_toZFSet_iff.1 (g ((equivShrink _).symm i)).2
      show (g ((equivShrink _).symm i)).1.rank < c.ord
      rw [← hb', rank_toZFSet]; exact hb
    have hsup : ⨆ i, r i + 1 < c.ord := by
      apply iSup_lt_of_lt_cof
      · rw [hc.cof_ord]
        have : #(Shrink.{u} α.toZFSet) = α.card := card_toZFSet α
        rw [this]; exact lt_ord.1 hα
      · intro i
        exact (isSuccLimit_ord hc.aleph0_le).succ_lt (hr i)
    refine ⟨_, toZFSet_mem_toZFSet_iff.2 hsup, fun x y hxy ↦ ?_⟩
    obtain ⟨hx, rfl⟩ := (hg _ _).1 hxy
    obtain ⟨b, hb, hb'⟩ := mem_toZFSet_iff.1 (g ⟨x, hx⟩).2
    rw [← hb']
    refine toZFSet_mem_toZFSet_iff.2 ?_
    have h8 : r (equivShrink _ ⟨x, hx⟩) = b := by
      show (g ((equivShrink _).symm (equivShrink _ ⟨x, hx⟩))).1.rank = b
      rw [Equiv.symm_apply_apply, ← hb', rank_toZFSet]
    rw [← h8]
    exact lt_of_lt_of_le (lt_succ _) (Ordinal.le_iSup (fun i ↦ r i + 1) (equivShrink _ ⟨x, hx⟩))

end NoAronszajnTests
