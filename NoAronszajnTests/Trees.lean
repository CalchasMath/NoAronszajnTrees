module

public import NoAronszajnTests.Cardinals

/-!
# Aronszajn trees in the universe of sets

In `ZFSet` an Aronszajn tree in the sense of the statement is the same as an Aronszajn tree in the
sense of the textbooks (`aronszajn_iff`). The textbook notion is written here once more, for a type
with a relation, with Mathlib's order types and cardinals, and without any definition of the
statement (`TextbookTree`, `TextbookKTree`, `TextbookAronszajn`).

`standard_model`: the conclusion of the main theorem, read in the universe of sets, says that for
every regular cardinal κ > ℵ₁ there is no κ-Aronszajn tree.
-/

@[expose] public section

open Cardinal FirstOrder Ordinal Order
set_option linter.style.haveILetI false
set_option linter.unusedVariables false
universe u

namespace NoAronszajnTests

open NoAronszajn

/-! ## The textbook notions -/

/-- Tree (Jech 9.10, Kunen II.5.1): a strict partial order in which the predecessors of every node
are well-ordered. -/
structure TextbookTree {T : Type u} (lt : T → T → Prop) : Prop where
  irrefl : ∀ x, ¬ lt x x
  trans : ∀ x y z, lt x y → lt y z → lt x z
  wo : ∀ t, IsWellOrder {x // lt x t} (fun x y ↦ lt x.1 y.1)

/-- The height of a node is the order type of the set of its predecessors. -/
noncomputable def TextbookTree.ht {T : Type u} {lt : T → T → Prop} (h : TextbookTree lt) (t : T) :
    Ordinal.{u} :=
  @Ordinal.type {x // lt x t} (fun x y ↦ lt x.1 y.1) (h.wo t)

/-- `κ`-tree: the height `sup {ht t + 1}` of the tree is `κ`, and all levels have size `< κ`. -/
def TextbookKTree (κ : Cardinal.{u}) {T : Type u} (lt : T → T → Prop) : Prop :=
  ∃ h : TextbookTree lt, (⨆ t, (h.ht t + 1)) = κ.ord ∧ ∀ α, #{t // h.ht t = α} < κ

/-- `κ`-Aronszajn tree (Kunen, Ch. II, §5): a `κ`-tree in which every chain has size `< κ`. -/
def TextbookAronszajn (κ : Cardinal.{u}) {T : Type u} (lt : T → T → Prop) : Prop :=
  TextbookKTree κ lt ∧ ∀ C : Set T, (∀ x ∈ C, ∀ y ∈ C, lt x y ∨ x = y ∨ lt y x) → #C < κ

/-! ## Facts about heights -/
section
variable {T : Type u} {lt : T → T → Prop} (h : TextbookTree lt)
include h

theorem ht_eq_typein {x t : T} (hx : lt x t) :
    h.ht x = @Ordinal.typein {x // lt x t} (fun x y ↦ lt x.1 y.1) (h.wo t) ⟨x, hx⟩ := by
  haveI := h.wo t
  haveI := h.wo x
  rw [← Ordinal.type_subrel]
  refine Ordinal.type_eq.2 ⟨⟨⟨fun y ↦ ⟨⟨y.1, h.trans _ _ _ y.2 hx⟩, y.2⟩, fun y ↦ ⟨y.1.1, y.2⟩,
    fun _ ↦ rfl, fun _ ↦ rfl⟩, Iff.rfl⟩⟩

theorem ht_lt {x t : T} (hx : lt x t) : h.ht x < h.ht t := by
  haveI := h.wo t
  rw [ht_eq_typein h hx]; exact typein_lt_type _ _

theorem ht_surj {t : T} {α : Ordinal.{u}} (hα : α < h.ht t) : ∃ x, lt x t ∧ h.ht x = α := by
  haveI := h.wo t
  obtain ⟨x, hx⟩ := typein_surj (fun x y : {x // lt x t} ↦ lt x.1 y.1) hα
  exact ⟨x.1, x.2, by rw [ht_eq_typein h x.2]; exact hx⟩

theorem ht_lt_iff {t x y : T} (hx : lt x t) (hy : lt y t) : h.ht x < h.ht y ↔ lt x y := by
  haveI := h.wo t
  rw [ht_eq_typein h hx, ht_eq_typein h hy]; exact typein_lt_typein _

theorem ht_inj {t x y : T} (hx : lt x t) (hy : lt y t) (e : h.ht x = h.ht y) : x = y := by
  haveI := h.wo t
  rw [ht_eq_typein h hx, ht_eq_typein h hy] at e
  exact congrArg Subtype.val (typein_injective _ e)

theorem comparable {t x y : T} (hx : lt x t) (hy : lt y t) : lt x y ∨ x = y ∨ lt y x := by
  rcases lt_trichotomy (h.ht x) (h.ht y) with e | e | e
  · exact Or.inl ((ht_lt_iff h hx hy).1 e)
  · exact Or.inr (Or.inl (ht_inj h hx hy e))
  · exact Or.inr (Or.inr ((ht_lt_iff h hy hx).1 e))
end

/-! ## Trees on a type coded by sets -/

/-- The set `A` with the set `R` of pairs is a copy of `(T,lt)`, where `t` becomes the set `g t`. -/
structure Codes {T : Type u} (lt : T → T → Prop) (g : T → ZFSet.{u}) (A R : ZFSet.{u}) : Prop where
  inj : Function.Injective g
  nodes : ∀ z, z ∈ A ↔ ∃ t, g t = z
  rel : ∀ x y, Rel Mem R (g x) (g y) ↔ lt x y

section
variable {T : Type u} {lt : T → T → Prop} {g : T → ZFSet.{u}} {A R : ZFSet.{u}}

theorem Codes.mem (c : Codes lt g A R) (t : T) : Mem (g t) A := (c.nodes _).2 ⟨t, rfl⟩

theorem tree_iff (c : Codes lt g A R) : IsTree Mem A R ↔ TextbookTree lt := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨fun x hx ↦ h1 _ (c.mem x) ((c.rel _ _).2 hx), fun x y z hxy hyz ↦ (c.rel _ _).1
      (h2 _ _ _ (c.mem x) (c.mem y) (c.mem z) ((c.rel _ _).2 hxy) ((c.rel _ _).2 hyz)), fun t ↦ ?_⟩
    refine { trichotomous := ?_, wf := ?_ }
    · intro a b hab hba
      rcases h3 _ _ _ (c.mem t) (c.mem a.1) (c.mem b.1) ((c.rel _ _).2 a.2) ((c.rel _ _).2 b.2)
          with e | e | e
      · exact absurd ((c.rel _ _).1 e) hab
      · exact Subtype.ext (c.inj e)
      · exact absurd ((c.rel _ _).1 e) hba
    · rw [WellFounded.wellFounded_iff_has_min]
      rintro s ⟨x0, hx0⟩
      let s' : ZFSet.{u} := ZFSet.sep (fun z ↦ ∃ x ∈ s, g x.1 = z) A
      have hs' : ∀ z, Mem z s' ↔ ∃ x ∈ s, g x.1 = z := by
        intro z
        show z ∈ ZFSet.sep _ A ↔ _
        rw [ZFSet.mem_sep]
        exact ⟨fun hz ↦ hz.2, fun hz ↦ ⟨by obtain ⟨x, _, rfl⟩ := hz; exact c.mem _, hz⟩⟩
      obtain ⟨x, hx, hmin⟩ := h4 (g t) s' (c.mem t) ⟨_, (hs' _).2 ⟨x0, hx0, rfl⟩⟩ (by
        intro z hz
        obtain ⟨x, _, rfl⟩ := (hs' z).1 hz
        exact ⟨c.mem _, (c.rel _ _).2 x.2⟩)
      obtain ⟨m, hm, rfl⟩ := (hs' x).1 hx
      exact ⟨m, hm, fun y hy hym ↦ hmin _ ((hs' _).2 ⟨y, hy, rfl⟩) ((c.rel _ _).2 hym)⟩
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x hx hxx
      obtain ⟨t, rfl⟩ := (c.nodes _).1 hx
      exact h.irrefl t ((c.rel _ _).1 hxx)
    · intro x y z hx hy hz hxy hyz
      obtain ⟨x, rfl⟩ := (c.nodes _).1 hx
      obtain ⟨y, rfl⟩ := (c.nodes _).1 hy
      obtain ⟨z, rfl⟩ := (c.nodes _).1 hz
      exact (c.rel _ _).2 (h.trans _ _ _ ((c.rel _ _).1 hxy) ((c.rel _ _).1 hyz))
    · intro t x y ht hx hy hxt hyt
      obtain ⟨x, rfl⟩ := (c.nodes _).1 hx
      obtain ⟨y, rfl⟩ := (c.nodes _).1 hy
      obtain ⟨t, rfl⟩ := (c.nodes _).1 ht
      rw [c.rel] at hxt hyt
      rw [c.rel, c.rel]
      rcases comparable h hxt hyt with e | e | e
      · exact Or.inl e
      · exact Or.inr (Or.inl (by rw [e]))
      · exact Or.inr (Or.inr e)
    · rintro t s ht ⟨x, hx⟩ hs
      obtain ⟨t, rfl⟩ := (c.nodes _).1 ht
      haveI := h.wo t
      obtain ⟨x', rfl⟩ := (c.nodes _).1 (hs x hx).1
      obtain ⟨m, hm, hmin⟩ := (h.wo t).wf.has_min {y | g y.1 ∈ s}
          ⟨⟨x', (c.rel _ _).1 (hs _ hx).2⟩, hx⟩
      refine ⟨g m.1, hm, fun y hy hym ↦ ?_⟩
      obtain ⟨y', rfl⟩ := (c.nodes _).1 (hs y hy).1
      exact hmin ⟨y', (c.rel _ _).1 (hs _ hy).2⟩ hy ((c.rel _ _).1 hym)

/-- The height in the sense of the statement is the textbook height. -/
theorem height_iff (c : Codes lt g A R) (h : TextbookTree lt) (t : T) (a : ZFSet.{u}) :
    HasHeight Mem A R (g t) a ↔ a = (h.ht t).toZFSet := by
  haveI := h.wo t
  constructor
  · rintro ⟨ho, p, f, hp, hf, hiso⟩
    obtain ⟨o, rfl⟩ := (isOrdinal_iff' a).1 ho
    obtain ⟨φ, hφ⟩ := exists_fun hf.1
    have hmp : ∀ x : {x // lt x t}, g x.1 ∈ p := fun x ↦ (hp _).2 ⟨c.mem _, (c.rel _ _).2 x.2⟩
    have hval : ∀ x : {x // lt x t}, ∃ b : Set.Iio o, b.1.toZFSet = (φ ⟨g x.1, hmp x⟩).1 := by
      intro x
      obtain ⟨b, hb, e⟩ := mem_toZFSet_iff.1 (φ ⟨g x.1, hmp x⟩).2
      exact ⟨⟨b, hb⟩, e⟩
    choose F hF using hval
    have hrel : ∀ x, Rel Mem f (g x.1) (F x).1.toZFSet := fun x ↦ (hφ _ _).2 ⟨hmp x, hF x⟩
    have hmono : ∀ x y : {x // lt x t}, F x < F y ↔ lt x.1 y.1 := by
      intro x y
      have := hiso _ _ _ _ (hrel x) (hrel y)
      rw [c.rel] at this
      rw [this]
      exact toZFSet_mem_toZFSet_iff.symm
    have hinj : Function.Injective F := by
      intro x y e
      rcases comparable h x.2 y.2 with e' | e' | e'
      · exact absurd ((hmono x y).2 e') (by rw [e]; exact lt_irrefl _)
      · exact Subtype.ext e'
      · exact absurd ((hmono y x).2 e') (by rw [e]; exact lt_irrefl _)
    have hsurj : Function.Surjective F := by
      rintro ⟨b, hb⟩
      obtain ⟨x, hx, _⟩ := hf.2 b.toZFSet (toZFSet_mem_toZFSet_iff.2 hb)
      obtain ⟨hxp, e⟩ := (hφ _ _).1 hx
      obtain ⟨hxA, hxt⟩ := (hp x).1 hxp
      obtain ⟨x', rfl⟩ := (c.nodes _).1 hxA
      refine ⟨⟨x', (c.rel _ _).1 hxt⟩, Subtype.ext (toZFSet_injective ?_)⟩
      rw [hF]; exact e.symm
    have : h.ht t = o := by
      rw [← type_toType o]
      refine type_eq.2 ⟨⟨(Equiv.ofBijective F ⟨hinj, hsurj⟩).trans ToType.mk.toEquiv, ?_⟩⟩
      intro x y
      show ToType.mk (F x) < ToType.mk (F y) ↔ _
      rw [OrderIso.lt_iff_lt]; exact hmono x y
    rw [this]
  · rintro rfl
    let p : ZFSet.{u} := ZFSet.sep (fun z ↦ Rel Mem R z (g t)) A
    have hp : ∀ z, Mem z p ↔ Mem z A ∧ Rel Mem R z (g t) := fun z ↦ ZFSet.mem_sep
    have hk : ∀ z : p, ∃ x : {x // lt x t}, g x.1 = z.1 := by
      rintro ⟨z, hz⟩
      obtain ⟨h1, h2⟩ := (hp z).1 hz
      obtain ⟨x, rfl⟩ := (c.nodes _).1 h1
      exact ⟨⟨x, (c.rel _ _).1 h2⟩, rfl⟩
    choose k hk using hk
    have hgk : ∀ x : {x // lt x t}, ∃ hx : g x.1 ∈ p, k ⟨g x.1, hx⟩ = x := by
      intro x
      have hx : g x.1 ∈ p := (hp _).2 ⟨c.mem _, (c.rel _ _).2 x.2⟩
      exact ⟨hx, Subtype.ext (c.inj (hk ⟨g x.1, hx⟩))⟩
    let r : {x // lt x t} → {x // lt x t} → Prop := fun x y ↦ lt x.1 y.1
    refine ⟨(isOrdinal_iff' _).2 ⟨_, rfl⟩, p, graph p (fun z ↦ (typein r (k z)).toZFSet), hp,
      ⟨isFunction_graph fun z ↦ toZFSet_mem_toZFSet_iff.2 (typein_lt_type r _), ?_⟩, ?_⟩
    · intro y hy
      obtain ⟨b, hb, rfl⟩ := mem_toZFSet_iff.1 hy
      obtain ⟨x, rfl⟩ := typein_surj r hb
      obtain ⟨hx, e⟩ := hgk x
      refine ⟨g x.1, rel_graph.2 ⟨hx, by rw [e]⟩, fun z hz ↦ ?_⟩
      obtain ⟨hz, e'⟩ := rel_graph.1 hz
      have := typein_injective r (toZFSet_injective e')
      rw [this]; exact (hk ⟨z, hz⟩).symm
    · intro x y b d hx hy
      obtain ⟨hx', rfl⟩ := rel_graph.1 hx
      obtain ⟨hy', rfl⟩ := rel_graph.1 hy
      rw [show Mem _ _ ↔ _ from toZFSet_mem_toZFSet_iff, typein_lt_typein]
      have e1 := hk ⟨x, hx'⟩
      have e2 := hk ⟨y, hy'⟩
      show Rel Mem R x y ↔ lt _ _
      rw [← c.rel, e1, e2]

theorem card_eq (c : Codes lt g A R) {P : T → Prop} {l : ZFSet.{u}}
    (hl : ∀ z, z ∈ l ↔ ∃ t, P t ∧ g t = z) :
    l.card = #{t // P t} := by
  apply Cardinal.lift_injective.{u+1}
  rw [← ZFSet.cardinalMk_coe_sort]
  have : Function.Bijective (fun t : {t // P t} ↦ (⟨g t.1, (hl _).2 ⟨t.1, t.2, rfl⟩⟩ : l)) := by
    constructor
    · intro x y e
      exact Subtype.ext (c.inj (congrArg Subtype.val e))
    · rintro ⟨z, hz⟩
      obtain ⟨t, ht, rfl⟩ := (hl z).1 hz
      exact ⟨⟨t, ht⟩, rfl⟩
  have := Cardinal.lift_mk_eq'.2 ⟨Equiv.ofBijective _ this⟩
  rw [this]; exact (Cardinal.lift_id'.{u, u+1} _).symm

/-- The `κ`-trees of the statement are the textbook `κ`-trees. -/
theorem ktree_iff (c : Codes lt g A R) {κ : Cardinal.{u}} (hκ : 0 < κ) :
    IsKTree Mem κ.ord.toZFSet A R ↔ TextbookKTree κ lt := by
  constructor
  · rintro ⟨h0, h1, h2⟩
    have h := (tree_iff c).1 h0
    have hlt : ∀ t, h.ht t < κ.ord := by
      intro t
      obtain ⟨a, ha, hh⟩ := h1 _ (c.mem t)
      rw [height_iff c h] at hh; subst hh
      exact toZFSet_mem_toZFSet_iff.1 ha
    refine ⟨h, le_antisymm (Ordinal.iSup_le fun t ↦ succ_le_of_lt (hlt t)) ?_, fun α ↦ ?_⟩
    · refine le_of_forall_lt fun α hα ↦ ?_
      obtain ⟨l, hl, ⟨x, hx⟩, _⟩ := h2 α.toZFSet (toZFSet_mem_toZFSet_iff.2 hα)
      obtain ⟨hxA, hh⟩ := (hl x).1 hx
      obtain ⟨t, rfl⟩ := (c.nodes _).1 hxA
      rw [height_iff c h] at hh
      have := toZFSet_injective hh
      rw [this]
      exact (lt_succ _).trans_le (Ordinal.le_iSup (fun t ↦ h.ht t + 1) t)
    · by_cases hα : α < κ.ord
      · obtain ⟨l, hl, _, b, hb, hi⟩ := h2 α.toZFSet (toZFSet_mem_toZFSet_iff.2 hα)
        have : l.card = #{t // h.ht t = α} := by
          apply card_eq c
          intro z
          rw [show z ∈ l ↔ _ from hl z]
          constructor
          · rintro ⟨hz, hh⟩
            obtain ⟨t, rfl⟩ := (c.nodes _).1 hz
            rw [height_iff c h] at hh
            exact ⟨t, (toZFSet_injective hh).symm, rfl⟩
          · rintro ⟨t, rfl, rfl⟩
            exact ⟨c.mem t, (height_iff c h t _).2 rfl⟩
        rw [← this]
        obtain ⟨β, hβ, rfl⟩ := mem_toZFSet_iff.1 hb
        rw [injects_iff, card_toZFSet] at hi
        exact hi.trans_lt (lt_ord.1 hβ)
      · have : IsEmpty {t // h.ht t = α} := ⟨fun t ↦ hα (t.2 ▸ hlt t.1)⟩
        rw [mk_eq_zero]; exact hκ
  · rintro ⟨h, hsup, hlev⟩
    have hlt : ∀ t, h.ht t < κ.ord := fun t ↦ by
      rw [← hsup]; exact (lt_succ _).trans_le (Ordinal.le_iSup (fun t ↦ h.ht t + 1) t)
    refine ⟨(tree_iff c).2 h, fun x hx ↦ ?_, fun a ha ↦ ?_⟩
    · obtain ⟨t, rfl⟩ := (c.nodes _).1 hx
      exact ⟨_, toZFSet_mem_toZFSet_iff.2 (hlt t), (height_iff c h t _).2 rfl⟩
    · obtain ⟨α, hα, rfl⟩ := mem_toZFSet_iff.1 ha
      let l : ZFSet.{u} := ZFSet.sep (fun z ↦ HasHeight Mem A R z α.toZFSet) A
      have hl : ∀ z, Mem z l ↔ Mem z A ∧ HasHeight Mem A R z α.toZFSet := fun z ↦ ZFSet.mem_sep
      have hl' : ∀ z, z ∈ l ↔ ∃ t, h.ht t = α ∧ g t = z := by
        intro z
        rw [show z ∈ l ↔ _ from hl z]
        constructor
        · rintro ⟨hz, hh⟩
          obtain ⟨t, rfl⟩ := (c.nodes _).1 hz
          rw [height_iff c h] at hh
          exact ⟨t, (toZFSet_injective hh).symm, rfl⟩
        · rintro ⟨t, rfl, rfl⟩
          exact ⟨c.mem t, (height_iff c h t _).2 rfl⟩
      refine ⟨l, hl, ?_, (#{t // h.ht t = α}).ord.toZFSet,
        toZFSet_mem_toZFSet_iff.2 (ord_lt_ord.2 (hlev α)), ?_⟩
      · rw [← hsup, Ordinal.lt_iSup_iff] at hα
        obtain ⟨t, ht⟩ := hα
        rcases (Order.lt_add_one_iff.1 ht).lt_or_eq with e | e
        · obtain ⟨x, _, hx⟩ := ht_surj h e
          exact ⟨g x, (hl' _).2 ⟨x, hx, rfl⟩⟩
        · exact ⟨g t, (hl' _).2 ⟨t, e.symm, rfl⟩⟩
      · rw [injects_iff, card_toZFSet, card_ord, card_eq c hl']

/-- A cofinal branch in the sense of the statement exists iff there is a chain of size `κ`. -/
theorem branch_iff (c : Codes lt g A R) {κ : Cardinal.{u}} (h : TextbookTree lt)
    (hlt : ∀ t, h.ht t < κ.ord) :
    (∃ B, IsCofinalBranch Mem κ.ord.toZFSet A R B) ↔
      ∃ C : Set T, (∀ x ∈ C, ∀ y ∈ C, lt x y ∨ x = y ∨ lt y x) ∧ κ ≤ #C := by
  constructor
  · rintro ⟨B, h1, h2, h3⟩
    refine ⟨{t | g t ∈ B}, fun x hx y hy ↦ ?_, ?_⟩
    · rcases h2 _ _ hx hy with e | e | e
      · exact Or.inl ((c.rel _ _).1 e)
      · exact Or.inr (Or.inl (c.inj e))
      · exact Or.inr (Or.inr ((c.rel _ _).1 e))
    · have : ∀ a : κ.ord.ToType, ∃ t : {t | g t ∈ B}, h.ht t.1 = (ToType.mk.symm a).1 := by
        intro a
        obtain ⟨z, hz, hh⟩ := h3 (ToType.mk.symm a).1.toZFSet
            (toZFSet_mem_toZFSet_iff.2 (ToType.mk.symm a).2)
        obtain ⟨t, rfl⟩ := (c.nodes _).1 (h1 _ hz)
        rw [height_iff c h] at hh
        exact ⟨⟨t, hz⟩, (toZFSet_injective hh).symm⟩
      choose F hF using this
      have hinj : Function.Injective F := by
        intro a b e
        have := (hF a).symm.trans ((congrArg (fun t ↦ h.ht t.1) e).trans (hF b))
        exact ToType.mk.symm.injective (Subtype.ext this)
      have := Cardinal.mk_le_of_injective hinj
      rwa [mk_toType, card_ord] at this
  · rintro ⟨C, hC, hκ⟩
    let B : ZFSet.{u} := ZFSet.sep (fun z ↦ ∃ t, g t = z ∧ ∃ d ∈ C, lt t d ∨ t = d) A
    have hB : ∀ t, Mem (g t) B ↔ ∃ d ∈ C, lt t d ∨ t = d := by
      intro t
      show g t ∈ ZFSet.sep _ A ↔ _
      rw [ZFSet.mem_sep]
      constructor
      · rintro ⟨_, t', e, hd⟩
        rwa [c.inj e] at hd
      · intro hd; exact ⟨c.mem t, t, rfl, hd⟩
    have hBA : ∀ x, Mem x B → Mem x A := fun x hx ↦ (ZFSet.mem_sep.1 hx).1
    refine ⟨B, hBA, fun x y hx hy ↦ ?_, fun a ha ↦ ?_⟩
    · obtain ⟨x, rfl⟩ := (c.nodes _).1 (hBA x hx)
      obtain ⟨y, rfl⟩ := (c.nodes _).1 (hBA y hy)
      obtain ⟨d, hd, hxd⟩ := (hB x).1 hx
      obtain ⟨e, he, hye⟩ := (hB y).1 hy
      rw [c.rel, c.rel, c.inj.eq_iff]
      -- everything lies below or at the larger of `d`, `e`
      have key : ∀ m, (lt x m ∨ x = m) → (lt y m ∨ y = m) → lt x y ∨ x = y ∨ lt y x := by
        rintro m (hx | rfl) (hy | rfl)
        · exact comparable h hx hy
        · exact Or.inl hx
        · exact Or.inr (Or.inr hy)
        · exact Or.inr (Or.inl rfl)
      rcases hC d hd e he with hde | rfl | hde
      · exact key e (Or.inl (by rcases hxd with h' | rfl; exacts [h.trans _ _ _ h' hde, hde])) hye
      · exact key d hxd hye
      · exact key d hxd (Or.inl (by rcases hye with h' | rfl; exacts [h.trans _ _ _ h' hde, hde]))
    · obtain ⟨α, hα, rfl⟩ := mem_toZFSet_iff.1 ha
      have : ∃ d ∈ C, α ≤ h.ht d := by
        by_contra hcon
        push Not at hcon
        have hinj : Function.Injective
            (fun d : C ↦ ToType.mk (⟨h.ht d.1, hcon _ d.2⟩ : Set.Iio α)) := by
          intro d e hde
          have e1 : h.ht d.1 = h.ht e.1 := congrArg Subtype.val (ToType.mk.injective hde)
          rcases hC _ d.2 _ e.2 with h' | h' | h'
          · exact absurd (ht_lt h h') (by rw [e1]; exact lt_irrefl _)
          · exact Subtype.ext h'
          · exact absurd (ht_lt h h') (by rw [e1]; exact lt_irrefl _)
        have := hκ.trans (Cardinal.mk_le_of_injective hinj)
        rw [mk_toType] at this
        exact absurd (lt_ord.1 hα) (not_lt.2 this)
      obtain ⟨d, hd, hαd⟩ := this
      rcases hαd.lt_or_eq with e | e
      · obtain ⟨x, hx, hxα⟩ := ht_surj h e
        exact ⟨g x, (hB x).2 ⟨d, hd, Or.inl hx⟩, (height_iff c h x _).2 (by rw [hxα])⟩
      · exact ⟨g d, (hB d).2 ⟨d, hd, Or.inr rfl⟩, (height_iff c h d _).2 (by rw [← e])⟩

/-- The Aronszajn trees of the statement are the textbook ones. -/
theorem aronszajn_iff (c : Codes lt g A R) {κ : Cardinal.{u}} (hκ : 0 < κ) :
    IsAronszajn Mem κ.ord.toZFSet A R ↔ TextbookAronszajn κ lt := by
  unfold IsAronszajn TextbookAronszajn
  rw [ktree_iff c hκ]
  refine and_congr_right fun hk ↦ ?_
  obtain ⟨h, hsup, _⟩ := hk
  rw [branch_iff c h (fun t ↦ by
    rw [← hsup]; exact (lt_succ _).trans_le (Ordinal.le_iSup (fun t ↦ h.ht t + 1) t))]
  push Not
  rfl

end

/-- Every relation on a type in `Type u` has a copy among the sets. -/
theorem exists_code {T : Type u} (lt : T → T → Prop) : ∃ g A R, Codes lt g A R := by
  let g : T → ZFSet.{u} := fun t ↦ (typein (WellOrderingRel (α := T)) t).toZFSet
  have hg : Function.Injective g := fun x y e ↦ typein_injective _ (toZFSet_injective e)
  refine ⟨g, ZFSet.range g,
    ZFSet.range (fun p : {p : T × T // lt p.1 p.2} ↦ ZFSet.pair (g p.1.1) (g p.1.2)),
    hg, fun z ↦ ZFSet.mem_range, fun x y ↦ ?_⟩
  rw [rel_iff, ZFSet.mem_range]
  constructor
  · rintro ⟨⟨⟨a, b⟩, hab⟩, e⟩
    obtain ⟨e1, e2⟩ := ZFSet.pair_inj.1 e
    have e1 := hg e1; have e2 := hg e2
    dsimp only at e1 e2 hab
    subst e1; subst e2; exact hab
  · intro hxy; exact ⟨⟨(x, y), hxy⟩, rfl⟩

/-- Every pair of sets `(A,R)` is a copy of a relation on a type in `Type u`. -/
theorem code_of_sets (A R : ZFSet.{u}) :
    ∃ (T : Type u) (lt : T → T → Prop) (g : T → ZFSet.{u}), Codes lt g A R :=
  ⟨Shrink.{u} A, fun x y ↦ Rel Mem R ((equivShrink A).symm x).1 ((equivShrink A).symm y).1,
    fun t ↦ ((equivShrink A).symm t).1,
    fun x y e ↦ (equivShrink A).symm.injective (Subtype.ext e),
    fun z ↦ ⟨fun hz ↦ ⟨equivShrink A ⟨z, hz⟩, by simp⟩,
      by rintro ⟨t, rfl⟩; exact ((equivShrink A).symm t).2⟩,
    fun _ _ ↦ Iff.rfl⟩

/-- The conclusion of the theorem, read in the standard model `(ZFSet, ∈)`, is the textbook
statement: for every regular cardinal `κ > ℵ₁` there is no `κ`-Aronszajn tree. -/
theorem standard_model : NoAronszajnTreesAboveOmega1 Mem.{u} ↔
    ∀ κ : Cardinal.{u}, ℵ₁ < κ → κ.IsRegular →
      ¬ ∃ (T : Type u) (lt : T → T → Prop), TextbookAronszajn κ lt := by
  constructor
  · rintro ⟨a, ha, h⟩ κ hκ hreg ⟨T, lt, hT⟩
    rw [isOmega1_iff] at ha; subst ha
    obtain ⟨g, A, R, c⟩ := exists_code lt
    refine h κ.ord.toZFSet (toZFSet_mem_toZFSet_iff.2 ?_) ((isRegular_iff _).2 ⟨κ, hreg, rfl⟩)
      ⟨A, R, (aronszajn_iff c hreg.pos).2 hT⟩
    rw [← ord_aleph]; exact ord_lt_ord.2 hκ
  · intro h
    refine ⟨_, (isOmega1_iff _).2 rfl, ?_⟩
    rintro k hk hreg ⟨A, R, hA⟩
    obtain ⟨κ, hκ, rfl⟩ := (isRegular_iff k).1 hreg
    obtain ⟨T, lt, g, c⟩ := code_of_sets A R
    refine h κ ?_ hκ ⟨T, lt, (aronszajn_iff c hκ.pos).1 hA⟩
    have := toZFSet_mem_toZFSet_iff.1 hk
    rwa [← ord_aleph, ord_lt_ord] at this

/-- In the universe of sets there are regular cardinals above `ω₁`. -/
theorem not_vacuous : ∃ a k : ZFSet.{u}, IsOmega1 Mem a ∧ Mem a k ∧ IsRegular Mem k :=
  ⟨_, (succ ℵ₁ : Cardinal.{u}).ord.toZFSet, (isOmega1_iff _).2 rfl,
    toZFSet_mem_toZFSet_iff.2 (by rw [← ord_aleph]; exact ord_lt_ord.2 (lt_succ _)),
    (isRegular_iff _).2 ⟨_, isRegular_succ aleph0_lt_aleph_one.le, rfl⟩⟩

end NoAronszajnTests
