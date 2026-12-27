module

public import NoAronszajnTests.Trees

/-!
# An example at a singular cardinal

`isAronszajn_example`: there are Aronszajn trees in the sense of `NoAronszajn.IsAronszajn`. At the
singular cardinal ℵ_ω the disjoint union of chains of length ω_n, for all natural numbers n, is one.
So the definition is not contradictory, and the word "regular" in the main theorem is needed.
-/

@[expose] public section

open Cardinal FirstOrder Ordinal Order
set_option linter.style.haveILetI false

namespace NoAronszajnTests

open NoAronszajn

/-- The order of `ω_n`. -/
def Lt (n : ℕ) (x y : (ω_ (n : Ordinal.{0})).ToType) : Prop := x < y
instance (n : ℕ) : IsWellOrder _ (Lt n) :=
    inferInstanceAs (IsWellOrder (ω_ (n : Ordinal.{0})).ToType (fun x y ↦ x < y))
theorem type_Lt (n : ℕ) : type (Lt n) = ω_ (n : Ordinal.{0}) := type_toType _

/-- The disjoint union of the ordinals `ω_n`, for all natural numbers `n`. -/
abbrev Comb : Type := Σ n : ℕ, (ω_ (n : Ordinal.{0})).ToType
/-- The tree order: two points are related if they lie on the same chain, in this order. -/
def combLt (x y : Comb) : Prop :=
  ∃ (n : ℕ) (a b : (ω_ (n : Ordinal.{0})).ToType), x = ⟨n, a⟩ ∧ y = ⟨n, b⟩ ∧ a < b

theorem combLt_iff {n : ℕ} {a b : (ω_ (n : Ordinal.{0})).ToType} :
    combLt ⟨n, a⟩ ⟨n, b⟩ ↔ a < b := by
  constructor
  · rintro ⟨m, a', b', h1, h2, h3⟩
    cases h1; cases h2; exact h3
  · intro h; exact ⟨n, a, b, rfl, rfl, h⟩

/-- The predecessors of `(n,b)` are the elements below `b`. -/
noncomputable def combIso (n : ℕ) (b : (ω_ (n : Ordinal.{0})).ToType) :
    Subrel (Lt n) (Lt n · b) ≃r (fun x y : {x // combLt x ⟨n, b⟩} ↦ combLt x.1 y.1) where
  toEquiv := Equiv.ofBijective (fun a ↦ ⟨⟨n, a.1⟩, combLt_iff.2 a.2⟩) (by
    constructor
    · intro x y e
      have := congrArg Subtype.val e
      simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at this
      exact Subtype.ext this
    · rintro ⟨_, m, a, b', rfl, h2, h3⟩
      cases h2
      exact ⟨⟨a, h3⟩, rfl⟩)
  map_rel_iff' := by intro x y; exact combLt_iff

theorem comb_tree : TextbookTree combLt where
  irrefl := by rintro ⟨n, a⟩ h; exact lt_irrefl _ (combLt_iff.1 h)
  trans := by
    rintro _ _ _ ⟨n, a, b, rfl, rfl, h⟩ ⟨m, b', d, h1, rfl, h'⟩
    cases h1; exact combLt_iff.2 (h.trans h')
  wo := by rintro ⟨n, b⟩; exact (combIso n b).symm.toRelEmbedding.isWellOrder

theorem comb_ht (n : ℕ) (b : (ω_ (n : Ordinal.{0})).ToType) :
    comb_tree.ht ⟨n, b⟩ = typein (Lt n) b := by
  haveI := comb_tree.wo ⟨n, b⟩
  rw [← type_subrel]
  exact (type_eq.2 ⟨combIso n b⟩).symm

theorem comb_aronszajn : TextbookAronszajn (ℵ_ ω) combLt := by
  classical
  have hn : ∀ n : ℕ, ℵ_ (n : Ordinal.{0}) < ℵ_ ω := fun n ↦ aleph_lt_aleph.2 (natCast_lt_omega0 n)
  have hc : ∀ n : ℕ, #((ω_ (n : Ordinal.{0})).ToType) = ℵ_ n :=
      fun n ↦ by rw [mk_toType, card_omega]
  refine ⟨⟨comb_tree, le_antisymm (Ordinal.iSup_le ?_) ?_, fun α ↦ ?_⟩, fun C hC ↦ ?_⟩
  · rintro ⟨n, b⟩
    rw [comb_ht]
    have h1 : typein (Lt n) b < ω_ (n : Ordinal.{0}) := by
      have := typein_lt_type (Lt n) b; rwa [type_Lt] at this
    exact succ_le_of_lt (lt_ord.2 ((lt_omega_iff_card_lt.1 h1).trans (hn n)))
  · refine le_of_forall_lt fun α hα ↦ ?_
    obtain ⟨n, hαn⟩ : ∃ n : ℕ, α < ω_ (n : Ordinal.{0}) := by
      rw [lt_ord] at hα
      by_contra hcon
      push Not at hcon
      have h1 : ∀ n : ℕ, ℵ_ (n : Ordinal.{0}) ≤ α.card := fun n ↦ by
        have := card_le_card (hcon n); rwa [card_omega] at this
      have h2 : ℵ_ ω ≤ α.card := by
        rw [aleph_limit isSuccLimit_omega0]
        refine ciSup_le' fun o ↦ ?_
        obtain ⟨m, hm⟩ := lt_omega0.1 o.2
        rw [hm]; exact h1 m
      exact absurd hα (not_lt.2 h2)
    obtain ⟨b, hb⟩ := typein_surj (Lt n) (by rw [type_Lt]; exact hαn)
    have := Ordinal.le_iSup (fun t ↦ comb_tree.ht t + 1) ⟨n, b⟩
    refine lt_of_lt_of_le ?_ this
    show α < comb_tree.ht ⟨n, b⟩ + 1
    rw [comb_ht, hb]; exact lt_succ _
  · refine lt_of_le_of_lt (b := ℵ₀) ?_ (by rw [← aleph_zero]; exact aleph_lt_aleph.2 omega0_pos)
    rw [← Cardinal.mk_nat]
    refine Cardinal.mk_le_of_injective (f := fun t : {t // comb_tree.ht t = α} ↦ t.1.1) ?_
    rintro ⟨⟨n, a⟩, ha⟩ ⟨⟨m, b⟩, hb⟩ e
    dsimp only at e
    subst e
    rw [comb_ht] at ha hb
    obtain rfl := typein_injective (Lt n) (ha.trans hb.symm)
    rfl
  · rcases C.eq_empty_or_nonempty with rfl | ⟨⟨n, b⟩, hb⟩
    · rw [Cardinal.mk_eq_zero]; exact aleph_pos _
    · refine lt_of_le_of_lt ?_ (hn n)
      rw [← hc]
      have hfst : ∀ x ∈ C, x.1 = n := by
        rintro x hx
        rcases hC x hx _ hb with ⟨m, a, b', h1, h2, _⟩ | rfl | ⟨m, a, b', h1, h2, _⟩
        · cases h2; rw [h1]
        · rfl
        · cases h1; rw [h2]
      refine Cardinal.mk_le_of_surjective (f := fun a : (ω_ (n : Ordinal.{0})).ToType ↦
        (if h : (⟨n, a⟩ : Comb) ∈ C then ⟨⟨n, a⟩, h⟩ else ⟨⟨n, b⟩, hb⟩ : C)) ?_
      rintro ⟨⟨m, a⟩, ha⟩
      obtain rfl : m = n := hfst _ ha
      exact ⟨a, by simp [ha]⟩

/-- There is an Aronszajn tree at ℵ_ω in the sense of the statement. -/
theorem isAronszajn_example : ∃ A R : ZFSet.{0}, IsAronszajn Mem (ℵ_ ω).ord.toZFSet A R := by
  obtain ⟨g, A, R, c⟩ := exists_code combLt
  exact ⟨A, R, (aronszajn_iff c (aleph_pos _)).2 comb_aronszajn⟩

end NoAronszajnTests
