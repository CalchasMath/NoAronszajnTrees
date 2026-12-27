module

public import NoAronszajn.Forcing.KnasterAndFactoring
public import NoAronszajn.LargeCardinals.Measures

/-!
# Normal measures on a cardinal

Let ξ be an inaccessible cardinal with a normal measure U, and let j be the embedding which is given
by U. Then ξ is represented by a function a, and what is true of ξ in the ultrapower is true of the
ordinal a(z) for almost every z. We call a(z) the point of z. In this chapter we show that almost
every point is an inaccessible cardinal, and that ξ is weakly compact. Both facts are well known.

In the usual proof one says that ξ is inaccessible in the ultrapower, because the ultrapower has the
same bounded subsets of ξ, and one applies the theorem of Łoś. We never leave the ground model, and
so we give the combinatorial form of the argument. Suppose that almost every a(z) is singular. Then
there is a cofinal function from some x(z) < a(z) to a(z). By normality x(z) has the same value x
for almost every z, and then, for each i < x, the value of the function at i is the same ordinal
c(i) for almost every z. But the ordinals c(i) are bounded by some y < ξ, since ξ is regular, and
almost every a(z) is larger than y. This is a contradiction.

We speak about an ordinal y < ξ, that is, about an element of `Idx ξ`, in terms of the set `Iio y`
of its predecessors. Its cardinality is #(Iio y), and y is a cardinal if and only if every x < y has
fewer predecessors than y.

## Main definitions

* `IsMeasurable`: ξ is inaccessible and carries a normal measure.

## Main results

* `IsNormalFineFor.isInaccessible`: almost every point of a normal measure is an inaccessible
  cardinal.
* `IsMeasurable.of_anticipatesBelow`: the hypothesis on ξ is satisfied by the cardinals of
  LargeCardinals/CardinalsWithMeasures.
* `IsMeasurable.isWeaklyCompact`: ξ is weakly compact.
-/

@[expose] public section

open Cardinal Set
universe u
noncomputable section

namespace TreeProperty
variable {ξ : Cardinal.{u}} {Z : Type u} {U : Measure ξ Z}

/-! ### Almost every point is an inaccessible cardinal

The ordinals below ξ can have as many predecessors as we like, as long as there are fewer than ξ. An
ordinal is a cardinal if and only if every smaller ordinal has fewer predecessors, and in this case
we can compute the cofinality with the predecessors. In the theorem we show that almost every point
a(z) is regular, and that it is closed under a function which exhausts the powers 2^c. Together this
means that a(z) is an inaccessible cardinal.
-/

/-- For every cardinal c < ξ there is an ordinal below ξ with at least c predecessors. -/
theorem exists_le_card_Iio {c : Cardinal.{u}} (h : c < ξ) : ∃ x : Idx ξ, c ≤ #(Iio x) := by
  obtain ⟨x, _, l⟩ := exists_initial_segment (univ : Set (Idx ξ)) (c := c)
    (h.trans_eq (mk_univ.trans (mk_ord_toType ξ)).symm)
  exact ⟨x, l.trans_eq (by rw [univ_inter])⟩

/-- Suppose that every x < y has fewer predecessors than y, that is, that y is a cardinal. Then the
cofinality of the set of these predecessors is the cofinality of this cardinal. -/
theorem cof_Iio_of_card_lt {y : Idx ξ} (card : ∀ x < y, #(Iio x) < #(Iio y)) :
    Order.cof (Iio y) = (#(Iio y)).ord.cof := by
  rw [Order.cof_Iio]
  congr 1
  refine le_antisymm (not_lt.mp fun l ↦ ?_) (ord_le.mpr (Ordinal.card_typein y).ge)
  obtain ⟨x, hx⟩ := Ordinal.typein_surj (α := Idx ξ) (· < ·) (l.trans (Ordinal.typein_lt_type _ _))
  refine (card x ((Ordinal.typein_lt_typein _).mp (hx.trans_lt l))).ne ?_
  exact (Ordinal.card_typein x).symm.trans (by rw [hx, card_ord])

/-- Let ξ be inaccessible, and let the measure be fine and normal for the ordinals below a(z) < ξ.
Then a(z) is an inaccessible cardinal for almost every z. -/
theorem IsNormalFineFor.isInaccessible (high : ξ.IsInaccessible) {a : Z → Idx ξ}
    (N : IsNormalFineFor U fun z ↦ Iio (a z)) :
    ∀ᶠ z in U, (#(Iio (a z))).IsInaccessible ∧ ∀ x < a z, #(Iio x) < #(Iio (a z)) := by
  choose g hg using fun x : Idx ξ ↦ exists_le_card_Iio
    (high.isStrongLimit.isStrongPrelimit (mk_predecessors_lt ξ x))
  -- Claim. For almost every z every function from an ordinal x < a(z) to a(z) is bounded in a(z).
  -- Otherwise x is the same for almost every z, and hence so are the values of the function. So
  -- they are bounded in ξ, and almost every a(z) is larger.
  have regular : ∀ᶠ z in U, ∀ x < a z, ∀ f : Iio x → Idx ξ, (∀ i, f i < a z) →
      ∃ y < a z, ∀ i, f i < y := by
    by_contra no
    obtain ⟨x, h⟩ := N.press (fun x z ↦ ∃ f : Iio x → Idx ξ, (∀ i, f i < a z) ∧
      ∀ y < a z, ∃ i, y ≤ f i) ((Ultrafilter.eventually_not.mpr no).mono fun z n ↦ by
        push Not at n
        obtain ⟨x, l, f, h, k⟩ := n
        exact ⟨x, l, f, h, k⟩)
    have _ : Nonempty (Iio x → Idx ξ) := ⟨Subtype.val⟩
    obtain ⟨f, hf⟩ := h.choice
    choose c hc using fun i ↦ N.press (fun y z ↦ f z i = y) (hf.mono fun z h ↦ ⟨_, h.1 i, rfl⟩)
    obtain ⟨y, hy⟩ := exists_strict_bound high.isRegular (mk_predecessors_lt ξ x) c
    obtain ⟨z, ⟨h, k⟩, l⟩ := ((hf.and (U.complete (mk_predecessors_lt ξ x) hc)).and
      (N.fine y)).exists
    obtain ⟨i, e⟩ := h.2 y l
    exact ((k i ▸ e).trans_lt (hy i)).false
  obtain ⟨w, hw⟩ := exists_le_card_Iio high.aleph0_lt
  filter_upwards [N.operation N g, regular, N.fine w] with z cl reg lw
  -- For x < a(z) the cardinal 2^|x| is smaller than |a(z)|, as a(z) is closed under g.
  have small (x) (hx : x < a z) : 2 ^ #(Iio x) < #(Iio (a z)) := ((hg x).trans_lt
    ((cantor _).trans_le (hg _))).trans_le (mk_le_mk_of_subset (Iio_subset_Iio (cl _ (cl x hx)).le))
  have card (x) (hx : x < a z) : #(Iio x) < #(Iio (a z)) := (cantor _).trans (small x hx)
  have under {c : Cardinal.{u}} (h : c < #(Iio (a z))) : ∃ x < a z, c ≤ #(Iio x) := by
    obtain ⟨x, hx, l⟩ := exists_initial_segment _ h
    exact ⟨x, hx, l.trans (mk_le_mk_of_subset inter_subset_right)⟩
  refine ⟨⟨hw.trans_lt (card w lw), ?_, fun {c} h ↦ ?_⟩, card⟩
  swap
  · obtain ⟨x, hx, l⟩ := under h
    exact (power_le_power_left two_ne_zero l).trans_lt (small x hx)
  -- So a(z) is a cardinal, and we have seen that it is regular.
  rw [← cof_Iio_of_card_lt card, Order.le_cof_iff]
  intro s cof
  by_contra! l
  obtain ⟨x, hx, k⟩ := under l
  have _ : Nonempty s := let ⟨y, hy, _⟩ := cof ⟨w, lw⟩; ⟨y, hy⟩
  obtain ⟨j⟩ := (Cardinal.le_def _ _).mp k
  obtain ⟨y, hy, h⟩ := reg x hx (fun i ↦ (Function.invFun j i).val.val) fun i ↦
    (Function.invFun j i).val.property
  obtain ⟨t, ht, k⟩ := cof ⟨y, hy⟩
  have := h (j ⟨t, ht⟩)
  rw [Function.leftInverse_invFun j.injective] at this
  exact (this.trans_le k).false

/-! ### Measurable cardinals

For chain conditions at ξ a normal measure on ξ is all that we need. We use it in two ways. A
measurable cardinal is weakly compact, and so the ξ-c.c. is preserved by products
(Forcing/KnasterAndFactoring). And almost every point of the measure is an inaccessible cardinal, to
which we apply what we know about the cardinals below ξ.
-/

/-- Say that ξ is measurable if and only if ξ is inaccessible and there is a normal measure on ξ. We
allow that the measure lives on any set Z, where ξ is represented by a function a. -/
structure IsMeasurable (ξ : Cardinal.{u}) : Prop where
  isInaccessible : ξ.IsInaccessible
  exists_normal : ∃ (Z : Type u) (U : Measure ξ Z) (a : Z → Idx ξ),
    IsNormalFineFor U fun z ↦ Iio (a z)

namespace IsMeasurable

/-- If ξ is inaccessible and some function on ξ anticipates all sets of size less than some χ > ξ,
then ξ is measurable. -/
theorem of_anticipatesBelow {f : SizeFunction ξ} {χ : Cardinal.{u}} (high : ξ.IsInaccessible)
    (below : ξ < χ) (h : f.AnticipatesBelow χ) : IsMeasurable ξ :=
  let ⟨Z, U, a, _, N, _⟩ := h PUnit
    (mk_punit.trans_lt ((one_lt_aleph0.trans high.aleph0_lt).trans below))
  ⟨high, Z, U, a, N⟩

/-- Every measurable cardinal is weakly compact. -/
theorem isWeaklyCompact (h : IsMeasurable ξ) : Posets.IsWeaklyCompact ξ := by
  obtain ⟨high, Z, U, a, N⟩ := h
  refine ⟨high, fun I X size few c ↦ ?_⟩
  obtain ⟨e⟩ : Nonempty (Idx ξ ≃ I) := Cardinal.eq.mp ((mk_ord_toType ξ).trans size.symm)
  -- Let x(α) be the colour of the pair (α,a(z)) for almost every z, and let y be the value of
  -- x(a(z)) for almost every z.
  choose x hx using fun α ↦ U.const few fun z ↦ c (e α) (e (a z))
  obtain ⟨y, hy⟩ := U.const few fun z ↦ x (a z)
  have _ : Nonempty (Idx ξ) := let ⟨z, _⟩ := hy.exists; ⟨a z⟩
  -- By recursion we choose an increasing sequence h such that x(h(α)) = y, and such that the pair
  -- (h(β),h(α)) has the colour y for every β < α. Here a(z) can serve as h(α), for almost every z.
  obtain ⟨h, _, hR⟩ := exists_recursive_sequence (I := Idx ξ) (fun _ γ ↦ x γ = y)
    (fun _ _ β γ ↦ β < γ ∧ c (e β) (e γ) = y) fun α f hf _ ↦ by
      obtain ⟨z, m, n⟩ := ((U.complete (mk_predecessors_lt ξ α) fun β ↦
        (N.fine (f β)).and (hx (f β))).and hy).exists
      exact ⟨a z, n, fun β ↦ ⟨(m β).1, (m β).2.trans (hf β)⟩⟩
  have mono : StrictMono h := fun α β l ↦ (hR α β l).1
  exact ⟨e ∘ h, e.injective.comp mono.injective, y, fun α β l ↦ (hR α β l).2⟩

end IsMeasurable

end TreeProperty
