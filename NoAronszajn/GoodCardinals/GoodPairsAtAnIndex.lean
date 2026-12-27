module

public import NoAronszajn.GoodCardinals.SeenFromOnePlace

/-!
# Good pairs at an index

Let p be a height of an index. In this chapter we show that ξ_p and its predecessor form a good pair
in the extension by the forcing at this index. We prove a little more, since other partial orderings
may stand beside the forcing at the index or come after it. We also consider the smallest prepared
cardinal θ, which is not a height. The forcing at the index alone does nothing for the trees of
height θ, but if a forcing M(β,τ,θ) stands beside it, then (τ,θ) is a good pair. In the applications
this will be a bridge from an older index.

**The idea.** In GoodCardinals/SeenFromOnePlace we have sorted the steps as they are seen from the
place p, and the theorem which we proved there has two hypotheses that are still open. They are
about the base, that is, about P with the preparations before p, and about what stands beside the
preparation of ξ_p. Let τ be the predecessor of ξ_p. Both hypotheses speak about a set of *levels*,
which are cardinals up to τ; at every level b the two partial orderings have to factor into a
<b-closed part and a b-Knaster one.

Which levels do we take? Recall that the Cohen part of the forcing for the height p has the width
a_s, where s is the place immediately before p, if there is one, and otherwise s = ⊥. This place is
the seat of p. The levels are the prepared cardinals ξ_i for s ≤ i < p. So if s is immediately
before p, then τ = ξ_s is the only level. Otherwise τ = μ⁺, where μ is the supremum of the levels,
and μ is singular.

At every level ξ_i the base factors in the simplest way. The preparations up to i are ξ_i-Knaster,
together with P, and the later ones are <ξ_i-directed closed.

What stands beside the preparation of ξ_p is not defined in the ground model, but it is presented by
a partial ordering of the ground model, in which the conditions are compared uniformly: the product
of the forcings for the smaller heights, of Cohen forcings, and of a partial ordering which presents
what stands beside the forcing at the index. In uniform comparison a Cohen part and the second
coordinate which is defined over it are independent of each other. Let us look at them at the level
ξ_i. A Cohen part of width a_j is <ξ_i-closed if i < j, and otherwise it is ξ_i-Knaster. The second
coordinate of the forcing for the height q is <ξ_i-closed if i < q, and otherwise it has at most ξ_i
elements and is ξ_i-Knaster. So every factor splits at every level, and there are only few factors.
In the terminology of PreparedCardinals/PrinciplesAtAPreparedCardinal this partial ordering is a
*companion*.

For the smallest place there is nothing to do here. The base is P, and what we need of it is left as
a hypothesis (`isGoodPair_start`).

In the last section we show that sets of size less than a prepared cardinal have few subsets in the
extension by the forcing at the index. We need this for the inverse limits. The inverse limit of a
run is centered over the base by few filters, and in order to find a small set which is dense for
the quotient, we have to know that there are few names for sets of these filters.

## Main definitions

* `PartialMemory.IndexData.levels`: the levels of a height.
* `PartialMemory.IndexData.Surroundings.BesideGround`: the partial ordering which presents what
  stands beside a height.
* `PartialMemory.IndexData.besideForcing`: a forcing M(β,τ,θ) beside the forcing at an index.

## Main results

* `PartialMemory.IndexData.baseAt`, `PartialMemory.IndexData.Surroundings.besideCompanion`: the two
  hypotheses are satisfied.
* `PartialMemory.IndexData.Surroundings.Continuation.isGoodPair`: ξ_p and its predecessor form a
  good pair.
* `PartialMemory.IndexData.isGoodPair`, `PartialMemory.IndexData.isRegular`,
  `PartialMemory.IndexData.factorsBeside`: the extension by the forcing at the index alone.
* `PartialMemory.IndexData.isGoodPair_beside`, `PartialMemory.IndexData.isGoodPair_start`: every
  height forms a good pair with its predecessor also if a forcing M(β,τ,θ) stands beside the forcing
  at the index, and (τ,θ) is a good pair.
* `PartialMemory.IndexData.few_subsets`: few subsets at an index.
-/

@[expose] public section

open Cardinal Set Order TauCeti.Forcing
open scoped Classical
universe u
noncomputable section

namespace TreeProperty.PartialMemory.IndexData
open Posets Iterations CohenByNames FullSupportIteration UniformIteration PreparedCardinal
open BV (closed_of_directed)
variable {K : Type u} [LinearOrder K] [WellFoundedLT K] {N : IndexData K} {P : Type u} [Preorder P]
    [OrderTop P]

/-! ### The levels of a height

Let p be a height, and let s be its seat. The levels are the prepared cardinals ξ_i for s ≤ i < p.
If there is a place immediately before p, then this is the seat, and ξ_s is the only level. It is
also the predecessor of ξ_p. Otherwise s = ⊥, and all smaller prepared cardinals are levels. In this
case their supremum μ is singular, and the predecessor of ξ_p is μ⁺.
-/

/-- The levels of the height p, for the predecessor of ξ_p: the prepared cardinals which belong to
places before p, but not before the seat of p. -/
def levels (N : IndexData K) (p : N.Height) : Levels (N.pred p) where
  set := {b | ∃ i : N.Place, N.seat p ≤ i ∧ i < p ∧ b = (N.prep i).ξ}
  high := fun _ ⟨i, _, _, e⟩ ↦ e ▸ (N.prep i).high
  le := fun _ ⟨_, _, h, e⟩ ↦ e ▸ N.ξ_le_pred h
  cuts := by
    rcases N.covBy_or_limit p with ⟨q, h⟩ | h
    · exact .inl ⟨q, (seat_of_covBy h).le, h.lt, pred_of_covBy h⟩
    -- Otherwise the predecessor of ξ_p is the successor of a singular cardinal.
    refine .inr ⟨N.supBefore p, pred_of_limit h, (cof_supBefore_lt h).2, fun ν hν ↦ ?_⟩
    obtain ⟨⟨q, hq⟩, l⟩ := exists_lt_of_lt_ciSup' hν
    exact ⟨_, ⟨q, (seat_of_limit h).trans_le bot_le, hq, rfl⟩, l, ξ_le_supBefore hq⟩

section
variable (few : #P < (N.prep ⊥).a) (measurable : ∀ j, IsMeasurable (N.prep j).ξ)
    (p : N.Height)

include few measurable in
/-- At every level the partial ordering over which the forcing for the height p is defined satisfies
the hypothesis `BaseAt`. The preparations up to the level are Knaster, and the others are closed. -/
theorem baseAt : ∀ b ∈ (N.levels p).set,
    BaseAt (N.Before P p) (N.Before P (N.seat p)) (N.width (N.seat p)) b := by
  rintro _ ⟨i, hs, hi, rfl⟩
  obtain ⟨i', next, hp⟩ := exists_covBy_le_of_lt hi
  -- The preparations from the place i' on are closed.
  have a := isClosed_line (N := N) (.Iio i')
  have closed : (tail (P := P) (Iio (p : N.Place) \ Iio i') a).IsDirectedClosed (N.prep i).ξ :=
    tail_directedClosed a (fun _ hj ↦ Iio_subset_Iio (not_lt.mp hj.2)) (fun j hj ↦
      ((N.prep j).name_directedClosed (N.card_before_lt few j)).mono
        (N.ξ_lt_b (next.lt.trans_le (not_lt.mp hj.2))).le) fun _ _ _ _ _ ↦ trivial
  let C := cover a (Iio_subset_Iio hp) (closed.refines (N.prep i).high.aleph0_lt.le)
  exact ⟨(N.width_lt _).trans_le (N.ξ_mono hs),
    ((N.card_before_lt few (N.seat p)).trans (N.prep _).below).trans_le (N.ξ_mono hs),
    _, _, _, _, C.onto, C.dense, closed_of_directed closed.fixed,
    .map (iso_onto (nextIso next).symm) (N.isKnasterAt_upto few measurable i)⟩

/-! ### What stands beside a height, in the ground model

In the last chapter we have found one name for everything that stands beside the preparation of ξ_p
and beside the forcing for the height p. It is presented by a partial ordering of the ground model:
in place of a Mitchell-type forcing we take the product of its Cohen conditions and its second
coordinate, where the conditions are compared uniformly, and in place of a Cohen part we take the
usual Cohen conditions, whose values are arbitrary names. Then we check at every level that each
factor splits.
-/

namespace Surroundings
open SmallSupport PartialFunctions
variable (S : N.Surroundings P) {Λ : Type u} [Preorder Λ]

/-- A partial ordering of the ground model which presents what stands beside the height p. Here Λ
presents the partial ordering beside the forcing at the index. -/
abbrev BesideGround (Λ : Type u) : Type u :=
  Λ × ((∀ q : Iio p, (N.parameters P few q).UniformCondition) × ∀ c : S.OtherCohenParts p,
    Fn (N.width (S.seatOf c.val)) (Idx (N.size S.κ c.val)) (BitName (N.Before P (S.seatOf c.val))))

/-- This is the presentation. -/
def besidePresentation (l : GroundPresentation S.beside Λ) :
    GroundPresentation (S.besideHeight few p) (S.BesideGround few p Λ) :=
  (l.pull _).both ((GroundPresentation.all fun q : Iio p ↦
    (N.parameters P few q).presentation.pull _).both (.all fun c : S.OtherCohenParts p ↦
      (cohenPresentation (N.width_reg (S.seatOf c.val)).aleph0_le _ _).pull _))

/-- It is a companion in the sense of PreparedCardinals/PrinciplesAtAPreparedCardinal, if this is
true for Λ. At a level ξ_i the forcing for a smaller height q is ξ_i-Knaster if q ≤ i, and it is
<ξ_i-closed if i lies before the seat of q. If i lies between them, then the Cohen part is
ξ_i-Knaster and the second coordinate is <ξ_i-closed. -/
theorem besideCompanion (E : (N.prep p).Companion (N.levels p) Λ) :
    (N.prep p).Companion (N.levels p) (S.BesideGround few p Λ) := by
  have low {i : N.Place} (h : i < p) : (N.prep i).ξ < (N.prep p).b := N.ξ_lt_b h
  have start (b) (hb : b ∈ (N.levels p).set) : (N.prep ⊥).a < b := by
    obtain ⟨i, _, _, rfl⟩ := hb
    exact (N.a_mono i).trans_lt (N.prep i).below
  have a₀ := (N.prep ⊥).below.trans (low (WithBot.bot_lt_coe p))
  have few₁ : #(Iio p) < (N.prep ⊥).a := (mk_le_of_injective (f := fun q : Iio p ↦
    (q.val : N.Place)) (WithBot.coe_injective.comp Subtype.val_injective)).trans_lt
      (N.card_place_lt.trans (N.prep ⊥).lt)
  have few₂ : #(S.OtherCohenParts p) < (N.prep ⊥).a := (mk_le_of_injective
    (f := fun c : S.OtherCohenParts p ↦ (Step.cohen c.val : N.Step)) fun _ _ e ↦
      Subtype.ext (Step.cohen.inj e)).trans_lt card_step_lt
  have values {i : N.Place} {d} (big : d.IsInaccessible) (h : (N.prep i).ξ ≤ d) :
      #(BitName (N.Before P i)) < d := letters big.isStrongLimit
    (((N.card_before_lt few i).trans (N.prep i).below).trans_le h)
  refine E.prod ((Preparation.Companion.pi (few₁.trans a₀) (fun b hb ↦ few₁.trans (start b hb))
    fun q ↦ .mitchell _ ((low (WithBot.coe_lt_coe.mpr q.property)).trans (N.prep p).b_lt) ?_).prod
      (.pi (few₂.trans a₀) (fun b hb ↦ few₂.trans (start b hb)) fun c ↦ .cohen (N.width_reg _)
        ((N.width_lt _).trans (low c.property.2)).le
          (values (N.prep p).high ((low c.property.2).trans (N.prep p).b_lt).le) ?_ _))
  · rintro _ ⟨i, _, _, rfl⟩
    rcases lt_or_ge i (N.seat q) with l | l
    · exact .inl (N.ξ_lt_width l).le
    rcases lt_or_ge i (q.val : N.Place) with l' | l'
    · exact .inr (.inr ⟨(N.width_lt _).trans_le (N.ξ_mono l), ((N.card_before_lt few _).trans
        (N.prep _).below).trans_le (N.ξ_mono l), N.ξ_le_pred l'⟩)
    exact .inr (.inl (N.ξ_mono l'))
  rintro _ ⟨i, _, _, rfl⟩
  rcases lt_or_ge i (S.seatOf c.val) with l | l
  · exact .inl (N.ξ_lt_width l).le
  exact .inr ⟨(N.width_lt _).trans_le (N.ξ_mono l), values (N.prep i).high (N.ξ_mono l)⟩

end Surroundings

end

/-! ### The good pair at a height

Now we apply the theorem of the last chapter to the place p. Since there is no last height, there is
a next one.
-/

section
variable {χ : Cardinal.{u}} (T : N.HasLargeCardinals χ) {B : Type u} [CompleteBooleanAlgebra B]

include T in
/-- Let p be a height. Suppose that the partial ordering beside the forcing at the index is
θ-Knaster if its conditions are compared uniformly, that it is presented by a companion, and that
the last step has lower bounds. Then, in the extension by all steps, ξ_p and its predecessor form a
good pair. -/
theorem Surroundings.Continuation.isGoodPair [NoMaxOrder K] {S : N.Surroundings P}
    {few : #P < (N.prep ⊥).a} {L : S.Continuation few}
    (bd : ∀ j, HasLowerBounds (N.prep j).ξ (L.part ⊤).take L.name)
    (thin : IsKnasterAt (N.prep ⊥).ξ S.beside.TermForcing) (hB : #S.B < χ) (hκ : S.κ < χ)
    (p : N.Height) {Λ : Type u} [Preorder Λ] (l : GroundPresentation S.beside Λ)
    (E : (N.prep p).Companion (N.levels p) Λ)
    (m : CompletionMap L.iteration.toName.TwoStep B) :
    Centering.IsGoodPair B (N.pred p) (N.prep p).ξ := by
  obtain ⟨q, next⟩ := exists_covBy_of_wellFoundedLT (not_isMax p)
  have big := N.b_inaccessible p
  have a₀ := (N.prep ⊥).below.trans (N.ξ_lt_b (WithBot.bot_lt_coe p))
  exact L.isGoodPair_of_side (WithBot.coe_covBy_coe.mpr next) T thin hB hκ (N.parameters P few p)
    (L.besideDescription p) (bd q) (N.card_lineOn_lt big a₀.le (few.trans a₀) fun _ ↦ N.ξ_lt_b)
      (N.pred_lt_b p).le (baseAt few T.measurable p) (S.besidePresentation few p l)
        (S.besideCompanion few p E) m

/-! ### The forcing at an index alone

Suppose that nothing stands beside the forcing at the index, and that no further step comes after
it. Then we obtain what we need to know about the extension by P and the forcing at the index: every
height forms a good pair with its predecessor, and all prepared cardinals remain regular.
-/

/-- The partial ordering with one element is presented by itself. -/
def onePointPresentation (P : Type u) [Preorder P] : GroundPresentation
    (PosetName.ofGround P PUnit.{u+1}) PUnit.{u+1} where
  val := id
  mono h _ := h
  on _ y := ⟨y, le_rfl⟩
  merge _ _ _ := ⟨⟨⟩, le_rfl, le_rfl, le_rfl, le_rfl⟩

section
variable (few : #P < (N.prep ⊥).a) (m : CompletionMap (N.name P few).TwoStep B)

include T few m

/-- Let p be a height. In the extension by P and the forcing at the index, ξ_p and its predecessor
form a good pair. -/
theorem isGoodPair [NoMaxOrder K] (p : N.Height) : Centering.IsGoodPair B (N.pred p) (N.prep p).ξ :=
  Surroundings.Continuation.isGoodPair T (fun _ ↦ (Surroundings.none N P).alone_hasBounds few)
    (N.onePoint_isKnasterAt P) (mk_punit.trans_lt ((N.one_lt ⊥).trans (T.below ⊥))) T.high.pos p
      (onePointPresentation _) .unit (congrCompletion (N.nameIso P few).symm m)

/-- All prepared cardinals remain regular. -/
theorem isRegular (j : N.Place) : PreservesRegular B (N.prep j).ξ :=
  Surroundings.Continuation.isRegular _ (Surroundings.alone_hasBounds few _) T.measurable
    (N.onePoint_isKnasterAt P) (congrCompletion (N.nameIso P few).symm m)

omit m [CompleteBooleanAlgebra B] in
/-- P and the forcing at the index factor at every prepared cardinal. -/
theorem factorsBeside (j : N.Place) {Z : Type u} [Preorder Z] (cc : ChainCondition (N.prep j).ξ Z) :
    FactorsUpToProjection (N.prep j).ξ (N.name P few).TwoStep Z :=
  (Surroundings.Continuation.factorsBeside _ (Surroundings.alone_hasBounds few _) T.measurable
    (N.onePoint_isKnasterAt P) cc).down (projectionOfIso (N.nameIso P few).symm) (iso_onto _)

end

/-! ### A bridge beside the forcing at an index

Let a forcing M(β,τ,θ) be defined over P, where θ is the smallest prepared cardinal, and let it
stand beside the forcing at the index. In the applications this is a bridge from an older index. If
its conditions are compared uniformly, then it is θ-Knaster, and it is presented by a companion. So
every height still forms a good pair with its predecessor. In addition (τ,θ) is a good pair, if P
satisfies the hypothesis on the base. To see this we stand at the place ⊥. Then M(β,τ,θ) plays the
role of the forcing for this place, and there is nothing else beside the preparation of θ.
-/

section
variable {V : Type u} [Preorder V] {π : Projection (N.Before P ⊥) V} {β τ : Cardinal.{u}}
    (r : MitchellParameters π β τ N.θ)

/-- A forcing M(β,τ,θ) beside the forcing at one index. It is defined over P with all preparations
before the place ⊥, which is the same as P. -/
abbrev besideForcing : PosetName P r.Condition := r.forcing.pull (projectionOfIso (N.startIso P))

/-- So it does not matter whether we regard this forcing and another one as names over P, or over P
with all preparations before the place ⊥. -/
def besideIso {Y : Type u} (U : PosetName P Y) :
    ((U.initial (.ofIso (N.startIso P))).prodName r.forcing).TwoStep ≃o
      (U.prodName (besideForcing r)).TwoStep where
  toEquiv := (N.startIso P).symm.toEquiv.prodCongr (.refl _)
  map_rel_iff' {x _} := and_congr (N.startIso P).symm.le_iff_le (and_congr_right'
    (PosetName.le_congr r.forcing ((N.startIso P).apply_symm_apply x.1)))

/-- The forcing at one index with M(β,τ,θ) beside it. -/
def withMitchell : N.Surroundings P :=
  .withForcing r.forcing r.largest (fun _ _ ↦ ⟨r.cohen_top _ _, r.second_top _ _⟩)
    (refines_after r.cohen_refines r.second_refines)

/-- The term forcing of M(β,τ,θ) is θ-Knaster. -/
theorem withMitchell_isKnasterAt : IsKnasterAt N.θ (withMitchell r).beside.TermForcing :=
  r.uniform_isKnasterAt.pull (fun x ↦ x.val) fun _ _ ⟨z, a, b⟩ ↦
    ⟨⟨z⟩, r.presentation.mono a, r.presentation.mono b⟩

variable (few : #P < (N.prep ⊥).a)
    (m : CompletionMap ((N.name P few).prodName (besideForcing r)).TwoStep B)

include T r few m

/-- In the extension by P, the forcing at the index, and the forcing M(β,τ,θ) beside it, every
height and its predecessor form a good pair. -/
theorem isGoodPair_beside [NoMaxOrder K] (p : N.Height) :
    Centering.IsGoodPair B (N.pred p) (N.prep p).ξ := by
  -- At all levels of the height p the forcing M(β,τ,θ) is Knaster, since they are at least θ.
  refine Surroundings.Continuation.isGoodPair T (fun _ ↦ (withMitchell r).alone_hasBounds few)
    (withMitchell_isKnasterAt r) (r.card_condition_le.trans_lt (T.below ⊥)) T.high.pos p
      r.presentation
      (.mitchell r ((N.ξ_lt_b (WithBot.bot_lt_coe p)).trans (N.prep p).b_lt) ?_)
        (((withMitchell r).aloneDescription few rfl).completion m)
  rintro _ ⟨i, _, _, rfl⟩
  exact .inr (.inl (N.ξ_mono bot_le))

/-- Suppose that P has fewer than b elements and satisfies the hypothesis `BaseAt` at all levels for
τ, where the first preparation is <b-directed closed, and τ ≤ b. Then (τ,θ) is a good pair in this
extension. -/
theorem isGoodPair_start [Nonempty K] (few_b : #P < (N.prep ⊥).b) (low : τ ≤ (N.prep ⊥).b)
    {𝔟 : Levels τ} (base : ∀ b ∈ 𝔟.set, BaseAt (N.Before P ⊥) V β b) :
    Centering.IsGoodPair B τ N.θ := by
  -- Let q be the smallest height.
  obtain ⟨q, next⟩ := exists_covBy_of_wellFoundedLT (α := N.Place) (a := ⊥)
    (not_isMax_iff.mpr ⟨_, WithBot.bot_lt_coe (Classical.arbitrary K)⟩)
  obtain ⟨q, rfl⟩ := WithBot.ne_bot_iff_exists.mp (ne_bot_of_gt next.lt)
  let L := (withMitchell r).alone few
  have side : (L.lineDescription (IsLowerSet.Iio (⊥ : N.Place))).Further (L.side ⊥)
      (r.forcing.prodName (PosetName.ofGround _ PUnit.{u+1})) :=
    ((Description.Further.single L.nil (Step.beside : N.Step) (f := id) Function.surjective_id
      fun _ _ _ _ ↦ Iff.rfl).prod (.none L.nil) fun _ h ↦ h.elim).congr fun k ↦ by
    constructor
    · rintro ⟨h, h₁, h₂⟩
      match k with
      | ⊤ => exact ((WithTop.coe_lt_top _).not_ge h).elim
      | (.line i : N.Step) => exact (h₁ ⟨i, trivial, rfl⟩).elim
      | (.beside : N.Step) => exact .inl rfl
      | (.cohen c : N.Step) => exact (h₂ ⟨⟨c, le_bot_iff.mp (WithTop.coe_le_coe.mp h)⟩, rfl⟩).elim
      | (.second p : N.Step) =>
        exact (WithBot.coe_ne_bot (le_bot_iff.mp (WithTop.coe_le_coe.mp h))).elim
    rintro (rfl | h)
    · exact ⟨le_rfl, by rintro ⟨_, _, e⟩; simp at e, by rintro ⟨_, e⟩; simp at e⟩
    exact h.elim
  exact L.isGoodPair_of_side next T (withMitchell_isKnasterAt r)
    (r.card_condition_le.trans_lt (T.below ⊥)) T.high.pos r side
      ((withMitchell r).alone_hasBounds few) ((mk_congr (N.startIso P).toEquiv).symm.trans_lt few_b)
        low base (onePointPresentation _) .unit
          (((withMitchell r).aloneDescription few rfl).completion m)

end

end

/-! ### Few subsets

Let B be the completion of P with the forcing at the index. We show that in V^B sets of size less
than a prepared cardinal ξ_i have at most χ subsets, where χ is any inaccessible cardinal above ξ_i
and above those heights whose Cohen part has a place up to i. This is a statement about names: there
is a list of at most χ names for subsets such that every name for a subset is equal to one of them,
with Boolean value 1. (Which one it is need not be decided, of course.)

The argument is simple. The steps up to i have the ξ_i-c.c., and the others are <ξ_i-closed. So by
Easton's lemma the others add no new subsets of a set with fewer than ξ_i elements. The steps up to
i have fewer than χ conditions altogether, and so there are not more than χ names for subsets.
-/

/-- Let π be a projection from S to E which adds no new sequences of length less than d, and let E
have fewer than χ elements, where χ is inaccessible. Let B be a completion of S, and let I be a set
with fewer than d and fewer than χ elements. Then there is a list of at most χ names for subsets of
I such that every B-name for a subset of I is equal to one of them, with Boolean value 1. -/
theorem _root_.TreeProperty.fewSubsetNames_of_addsNoSequences {S E B I : Type u} [Preorder S]
    [Preorder E] [CompleteBooleanAlgebra B] {d χ : Cardinal.{u}} (m : CompletionMap S B)
    (π : Projection S E) (h : AddsNoSequences π d) (big : χ.IsInaccessible) (small : #E < χ)
    (few : #I < d) (few' : #I < χ) : FewSubsetNames B I χ :=
  let c := regularCompletionMap (P := E)
  ⟨I → RegularCompletion E, (mk_pi_lt big few' fun _ ↦ completion_small big c small).le,
    fun g i ↦ BV.inducedHom π c m (g i),
    StageMaps.addsNoSubsets_iff.mp (StageMaps.addsNoSubsets_of_projection c m h few)⟩

/-- Let i be a place, and let χ > ξ_i be an inaccessible cardinal which is larger than ξ_p for every
height p whose seat is at most i. Let B be a completion of P with the forcing at the index. Then for
every set I with fewer than ξ_i elements there is a list of at most χ names such that every B-name
for a subset of I is equal to one of them, with Boolean value 1. -/
theorem few_subsets (few : #P < (N.prep ⊥).a) (measurable : ∀ j, IsMeasurable (N.prep j).ξ)
    {B : Type u} [CompleteBooleanAlgebra B] (m : CompletionMap (N.name P few).TwoStep B)
    {i : N.Place} {χ : Cardinal.{u}} (big : χ.IsInaccessible) (below : (N.prep i).ξ < χ)
    (heights : ∀ p : N.Height, N.seat p ≤ i → (N.prep p).ξ < χ) {I : Type u}
    (small : #I < (N.prep i).ξ) : FewSubsetNames B I χ := by
  let L := (Surroundings.none N P).alone few
  -- The steps up to i have the ξ_i-chain condition, and the others are <ξ_i-closed.
  let Z := (L.upto i).cover fun k _ ↦ L.canCorrectNames k
  have reads : AddsNoSequences Z.restrict (N.prep i).ξ := Z.addsNoSequences (closed_pi fun k ↦
    L.term_isLtClosed (Surroundings.alone_hasBounds few _) (not_le.mp k.property)) (.of_cc
      (N.prep i).high.isRegular ((L.isKnasterAt_of_description measurable (N.onePoint_isKnasterAt P)
        (L.upto i)).cc (N.prep i).high))
  refine fewSubsetNames_of_addsNoSequences (congrCompletion (N.nameIso P few).symm m) _ reads big
    ?_ small (small.trans below)
  -- There are fewer than χ conditions for the steps up to i.
  have start : (N.prep ⊥).ξ < χ := (N.ξ_mono bot_le).trans_lt below
  have up {j : N.Place} (h : (j : WithTop N.Place) ≤ i) : (N.prep j).ξ < χ :=
    (N.ξ_mono (WithTop.coe_le_coe.mp h)).trans_lt below
  have one := one_lt_aleph0.trans big.aleph0_lt
  change #(P × ∀ k : {k | L.place k ≤ i}, WithLast ((Surroundings.none N P).Values few) PUnit k) < χ
  refine prod_small big.aleph0_lt.le ((few.trans (N.prep ⊥).below).trans start) (mk_pi_lt big
    ((mk_set_le _).trans_lt ((card_withTop_step_lt.trans (N.prep ⊥).below).trans start)) fun
      | ⟨⊤, _⟩ | ⟨(.beside : N.Step), _⟩ => mk_punit.trans_lt one
      | ⟨(.line j : N.Step), h⟩ => (N.prep j).card_forcing_le.trans_lt (up h)
      | ⟨(.cohen ⊤ : N.Step), _⟩ => (card_cohen_zero ⊥).trans_lt one
      | ⟨(.cohen (p : N.Height) : N.Step), h⟩ =>
        (card_cohen_height few p).trans_lt (heights p (WithTop.coe_le_coe.mp h))
      | ⟨(.second p : N.Step), h⟩ => (card_second few p).trans_lt (up h))

end TreeProperty.PartialMemory.IndexData
