module

public import NoAronszajn.BooleanModels.CollapseAndPreservation
public import NoAronszajn.MitchellForcing.CohenForcing
public import NoAronszajn.MitchellForcing.ReflectedPosets

/-!
# The Mitchell-type forcing M(β,τ,ξ), and how an embedding lifts to it

Let τ be a regular cardinal, and let ξ > τ be the critical point of an elementary embedding. We want
to collapse the cardinals between τ and ξ, so that ξ becomes the successor of τ, and afterwards
every tree of height ξ with levels of size at most τ should have a cofinal branch. The Lévy collapse
alone does not do this. If ξ becomes the successor of τ in this way, then τ^{<τ} = τ in the
extension, and by a theorem of Specker there is a tree of height τ⁺ without cofinal branches.
Mitchell's solution is to add ξ many subsets of a smaller cardinal β at the same time. They are
needed for the branch lemma.

**The idea.** Three cardinals determine the forcing: β < τ, which are regular, and ξ. The forcing is
defined over a partial ordering P with fewer than ξ elements, and a condition has two parts. The
*Cohen part* adds ξ Cohen subsets of β, where the values of the conditions are names over a partial
ordering V to which P projects. (At a first reading one may take V = P.) The *second part* adds for
every ordinal a < ξ a function from τ onto a. A condition of it decides fewer than τ values. The
value which belongs to a and to i < τ is given by a name for an element of a, over P and the Cohen
subsets with index less than a. It is this clause which makes the forcing different from the product
of the two parts. Apart from this the two parts are of the same kind: a condition is a partial
function with few entries whose values are names, and it extends another one if it is forced that
their values are equal. In the ground model we order the conditions of both parts by extension of
functions; see Forcing/OperationsOnNames.

How does an embedding j with critical point ξ lift to the extension by P and M(β,τ,ξ)? The partial
ordering P is small, and j does not move it. The Cohen part has been treated in
MitchellForcing/CohenForcing: there are new coordinates between ξ and j(ξ), and we have to force
with the conditions there. For the second part the situation is similar. The factors for ordinals
below ξ are not moved, and there are new factors for the ordinals a with ξ ≤ a < j(ξ). Their product
is the *residual forcing*. We represent its elements by functions p on the set Z on which the
measure lives, where p(z) is a condition for the factors which belong to ordinals from a(z) on; here
a is the function which represents ξ.

Over which partial ordering is the residual forcing defined? One would expect P and all Cohen
subsets, the old and the new ones. But we are free to compare its elements by conditions of P and of
the old Cohen part only. This makes the residual forcing independent of the new Cohen subsets, and
they may stand beside it. Moreover the residual forcing is forced to be <τ-directed closed in this
sense. The upshot is that the lifting exists in the extension by the residual forcing and the new
Cohen subsets, and that these are independent of each other (`MitchellParameters.lifting`).

In the forcing of Cummings and Foreman there is a further coordinate, which anticipates what is
forced later. We do not need it, since every cardinal ξ gets a preparation of its own; see
PreparedCardinals/PreparationOfACardinal.

## Main definitions

* `MitchellParameters`: the cardinals β, τ and ξ, with the partial orderings P and V.
* `MitchellParameters.cohen`, `MitchellParameters.second`, `MitchellParameters.forcing`: the Cohen
  part, the second part, and the forcing M(β,τ,ξ), as names.
* `MitchellParameters.residual`: the residual forcing.

## Main results

* `MitchellParameters.second_isKnasterAt`, `MitchellParameters.second_isLtClosed`: as a partial
  ordering of functions in the ground model the second part is ξ-Knaster and <τ-closed.
* `MitchellParameters.second_hasLowerBoundsInFilter`: the second part has lower bounds in the
  generic filter, for requests over a factor of P.
* `MitchellParameters.collapses`: the cardinals between τ and ξ are collapsed to τ.
* `MitchellParameters.residual_directedClosed`: the residual forcing is forced to be <τ-directed
  closed.
* `MitchellParameters.lifting`: the embedding lifts.
-/

@[expose] public section

open Cardinal Set Order TauCeti.Forcing
open scoped Classical
universe u
noncomputable section

namespace TreeProperty
open Posets Iterations CohenByNames
open BV (DirectedClosed)
variable {β τ ξ : Cardinal.{u}} {P V : Type u} [Preorder P] [Preorder V] {π : Projection P V}

/-! ### The definition

The forcing is defined over a partial ordering P, and the values of its Cohen conditions are names
over a partial ordering V to which P projects. At a first reading one may take V = P.
-/

/-- The cardinals of a forcing M(β,τ,ξ) over P whose Cohen conditions are named over V: β < τ are
regular, ξ > τ is inaccessible, and P and V have fewer than ξ elements. -/
structure MitchellParameters (π : Projection P V) (β τ ξ : Cardinal.{u}) : Prop where
  fits : CardinalsFit π β ξ
  low : τ.IsRegular
  lt : β < τ
  below : τ < ξ

/-- The set of the ordinals below a, with one additional element so that it is not empty. This set
is collapsed to τ at a. -/
abbrev CollapsedSet {ξ : Cardinal.{u}} (a : Idx ξ) := Option a.toOrd.val.ToType

/-- It has fewer than ξ elements, for a < ξ. -/
theorem card_collapsedSet_lt (inf : ℵ₀ ≤ ξ) (a : Idx ξ) : #(CollapsedSet a) < ξ := by
  rw [CollapsedSet, mk_option, mk_toType]
  exact add_lt_of_lt inf (lt_ord.mp a.toOrd.property) (one_lt_aleph0.trans_le inf)

namespace MitchellParameters
variable (r : MitchellParameters π β τ ξ)

/-- The Cohen part, as a P-name for a partial ordering. -/
abbrev cohen (_ : MitchellParameters π β τ ξ) : PosetName P (CohenCondition β V (Idx ξ)) :=
  cohenPoset β π (Idx ξ)

/-- The values which a condition of the second part may take at a coordinate (a,i): names for
elements of a, over P and the Cohen conditions below a. -/
abbrev Value (_ : MitchellParameters π β τ ξ) (a : Idx ξ) :=
  ElementName (Below β π a) (CollapsedSet a)

/-- A condition of P and the Cohen part compares two such names as follows. It is restricted to the
coordinates below a, and we ask whether it then forces the names to be equal. -/
def sameValue (a : Idx ξ) : PosetName r.cohen.TwoStep (r.Value a) :=
  (PosetName.equality (Below β π a) (CollapsedSet a)).onNames.pull (r.fits.part a).take

/-- The conditions of the second part: partial functions with fewer than τ entries. The coordinates
are the pairs (a,i) with a < ξ and i < τ, and the value at (a,i) is a name for the value at i of the
generic function from τ onto a. In the ground model these functions are ordered by extension. -/
abbrev SecondCoordinate := SmallSupport τ fun j : Idx ξ × Idx τ ↦ r.Value j.1

/-- The second part, as a name over P and the Cohen part. -/
abbrev second : PosetName r.cohen.TwoStep r.SecondCoordinate :=
  PosetName.supportProd τ fun j ↦ r.sameValue j.1

/-- The conditions: pairs of a Cohen condition and a condition of the second part. -/
abbrev Condition := CohenCondition β V (Idx ξ) × r.SecondCoordinate

/-- The forcing M(β,τ,ξ), as a P-name for a partial ordering. -/
abbrev forcing : PosetName P r.Condition := twoStep r.cohen r.second

/-! ### Size, closure and chain conditions

There are at most ξ conditions. As a partial ordering of functions in the ground model the second
part is <τ-closed and ξ-Knaster. It need not be forced to be <τ-directed closed, since P and the
Cohen part may add new names for requests. But it has lower bounds in the generic filter, for fewer
than τ requests over any factor of P. For its values are names which are compared by equality, and
for this comparison a directed set of any size has a lower bound. Both parts have largest
conditions, and names for conditions can be corrected. At the end we show that the cardinals between
τ and ξ are collapsed.
-/

include r in
/-- There are at most ξ coordinates. -/
theorem card_coordinates_le : #(Idx ξ × Idx τ) ≤ ξ :=
  prod_bound r.fits.high.aleph0_lt.le (mk_ord_toType ξ).le ((mk_ord_toType τ).trans_le r.below.le)

/-- There are fewer than ξ values which a condition of the second part may take at (a,i). -/
theorem card_value_lt (a : Idx ξ) : #(r.Value a) < ξ :=
  PosetName.card_elementName_lt r.fits.high.isStrongLimit (r.fits.card_below_lt a)
    (card_collapsedSet_lt r.fits.high.aleph0_lt.le a)

/-- The comparison of these values is symmetric. -/
theorem sameValue_isSymmetric (a : Idx ξ) : (r.sameValue a).IsSymmetric :=
  (PosetName.equality_isSymmetric _ _).pull _

/-- The second part has at most ξ conditions. -/
theorem card_second_le : #r.SecondCoordinate ≤ ξ :=
  mk_partial_functions_le r.fits.high r.below.le r.card_coordinates_le fun j ↦
    (r.card_value_lt j.1).le

/-- As a partial ordering of the ground model the second part is ξ-Knaster. -/
theorem second_isKnasterAt : IsKnasterAt ξ r.SecondCoordinate :=
  .sparse r.low.aleph0_le r.below fun j ↦ r.card_value_lt j.1

/-- As a partial ordering of the ground model the second part is <τ-closed. -/
theorem second_isLtClosed : IsLtClosed.{u, u} τ r.SecondCoordinate :=
  LtPartialFunction.isLtClosed r.low

/-- The second part has lower bounds in the generic filter, for fewer than τ requests over a factor
Q of P. -/
theorem second_hasLowerBoundsInFilter {Q : Type u} [Preorder Q] (h : Projection P Q) :
    HasLowerBoundsInFilter τ (r.cohen.fst.comp h) r.second :=
  hasLowerBoundsInFilter_supportProd r.low le_rfl fun j ↦ (hasLowerBoundsInFilter_of_all
    (PosetName.equality_directedClosed _ _) τ ((Below.fst j.1).comp h)).pull (r.fits.part j.1).take
      fun _ ↦ rfl

/-- In particular it has lower bounds. -/
theorem second_hasLowerBounds {Q : Type u} [Preorder Q] (h : Projection P Q) :
    HasLowerBounds τ (r.cohen.fst.comp h) r.second := (r.second_hasLowerBoundsInFilter h).weak

/-- Names for conditions of the second part can be corrected. -/
theorem second_refines : r.second.CanCorrectNames :=
  PosetName.supportProd_refines r.low.aleph0_le fun j ↦ r.sameValue_isSymmetric j.1

/-- Names for conditions of the Cohen part can be corrected. -/
theorem cohen_refines : r.cohen.CanCorrectNames :=
  PosetName.supportProd_refines r.fits.reg.aleph0_le fun _ ↦ bitPoset_isSymmetric.pull π

/-- The forcing has at most ξ conditions. -/
theorem card_condition_le : #r.Condition ≤ ξ := by
  refine prod_bound r.fits.high.aleph0_lt.le ?_ r.card_second_le
  exact mk_partial_functions_le r.fits.high r.fits.lt.le (mk_ord_toType ξ).le fun _ ↦
    r.fits.letters.le

/-- The largest condition of the Cohen part. -/
def largestCohen (r : MitchellParameters π β τ ξ) : CohenCondition β V (Idx ξ) :=
  SmallSupport.empty _ r.fits.reg.pos _

/-- It is forced to be a largest condition. -/
theorem cohen_top (p : P) (x) : r.cohen.le p x r.largestCohen :=
  PosetName.supportProd_le_empty _ r.fits.reg.pos _ _

/-- The largest condition of the second part. -/
def largestSecond : r.SecondCoordinate := SmallSupport.empty _ r.low.pos _

/-- It is forced to be a largest condition. -/
theorem second_top (e) (x : r.SecondCoordinate) : r.second.le e x r.largestSecond :=
  PosetName.supportProd_le_empty _ r.low.pos _ _

/-- The largest condition of the forcing. -/
def largest : r.Condition := (r.largestCohen, r.largestSecond)

/-- The forcing collapses the ordinals between τ and ξ to τ. -/
theorem collapses : Collapses r.forcing.TwoStep τ ξ := by
  intro a big
  have _ : Nonempty a.toOrd.val.ToType := mk_ne_zero_iff.mp (by
    rw [mk_toType]
    exact (lt_of_le_of_lt bot_le big).ne')
  have inf := r.low.aleph0_le
  -- A condition decides the value x at i if its entry at (a,i) is forced to be equal to x.
  let L : SurjectionName r.forcing.TwoStep (Idx τ) (CollapsedSet a) := {
    read p i x := ∃ m, p.2.2.lookup (a, i) = some m ∧
      (r.sameValue a).le (p.1, p.2.1) m (ElementName.const _ x)
    mono := by
      rintro p q i x l ⟨m, h, e⟩
      obtain ⟨m', h', e'⟩ := l.2.2 _ _ h
      exact ⟨m', h', (r.sameValue a).trans e' ((r.sameValue a).mono
        (show (show r.cohen.TwoStep from (q.1, q.2.1)) ≤ (p.1, p.2.1) from ⟨l.1, l.2.1⟩) e)⟩
    unique := by
      rintro p i x y ⟨m, h, e⟩ ⟨m', h', e'⟩
      obtain rfl := Option.some.inj (h.symm.trans h')
      obtain ⟨c, l, v, k⟩ := m.dense ((r.fits.part a).take (p.1, p.2.1))
      exact (e c l v x k rfl).symm.trans (e' c l v y k rfl)
    hit p x := by
      obtain ⟨i, no⟩ : ∃ i, (a, i) ∉ p.2.2.dom := by
        by_contra! all
        refine (mk_ord_toType τ).not_lt (lt_of_le_of_lt ?_ p.2.2.mk_dom_lt)
        exact mk_le_of_injective (f := fun i ↦ (⟨(a, i), all i⟩ : p.2.2.dom)) fun i i' h ↦
          congrArg (fun q : p.2.2.dom ↦ q.val.2) h
      let y := PosetName.changeAt inf p.2.2 (a, i) (ElementName.const _ x)
      refine ⟨(p.1, (p.2.1, y)), ⟨le_rfl, r.cohen.refl _ _, fun j b e ↦ ?_⟩, i, _,
        PosetName.here inf _ _ _, (r.sameValue a).refl _ _⟩
      have ne : j ≠ (a, i) := fun h ↦ no (h ▸ LtPartialFunction.mem_dom_iff_exists.mpr ⟨b, e⟩)
      exact ⟨b, (PosetName.away inf p.2.2 _ ne).trans e, (r.sameValue j.1).refl _ _⟩ }
  exact ⟨L.cover (·.getD (Classical.arbitrary _)) fun x ↦ ⟨some x, rfl⟩⟩

/-! ### The residual forcing

Let U be a measure for ξ, and let a(z) < ξ be ordinals for which the measure is fine and normal; so
the function a represents ξ in the ultrapower. The image of M(β,τ,ξ) under the embedding has the
coordinates below j(ξ). At the point z we call a coordinate late if it belongs to an ordinal from
a(z) on. The residual forcing is the ultraproduct of the products of the late factors. A condition
of P and the Cohen part is seen at z if its coordinates lie below a(z).
-/

variable (a : Idx ξ)

/-- The coordinates which belong to an ordinal from a on. -/
def lateSet : Set (Idx ξ × Idx τ) := {j | a ≤ j.1}

/-- The conditions of the product of the factors which belong to ordinals from a on. -/
abbrev LatePart := SmallSupport τ fun j : lateSet (τ := τ) a ↦ r.Value j.val.1

/-- The product of these factors, as a name over P and the Cohen part. -/
abbrev lateName : PosetName r.cohen.TwoStep (r.LatePart a) :=
  PosetName.supportProd τ fun j : lateSet (τ := τ) a ↦ r.sameValue j.val.1

/-- If the conditions of this product are compared by the Cohen conditions below a only, then the
product is forced to be <τ-directed closed. -/
theorem lateName_directedClosed :
    ((r.lateName a).initial (r.fits.part a)).IsDirectedClosed τ := by
  refine PosetName.supportProd_directedClosed r.low (T := fun j : lateSet (τ := τ) a ↦
    (r.sameValue j.val.1).initial (r.fits.part a)) fun ⟨j, l⟩ ↦ ?_
  exact (PosetName.equality_directedClosed _ _ τ).initial ((r.fits.part a).within (r.fits.part j.1)
    fun c ↦ Prod.ext rfl (restrictSupport_eq_self fun i h ↦
      show i < j.1 from lt_of_lt_of_le (c.property h) l))

variable {Z : Type u} {U : Measure ξ Z} {a : Z → Idx ξ} (N : IsNormalFineFor U fun z ↦ Iio (a z))

section
include N

/-- The measure is fine and normal for the conditions which are seen at z. -/
theorem seen_isNormalFineFor :
    IsNormalFineFor U fun z ↦ {c : r.cohen.TwoStep | c.2.dom ⊆ Iio (a z)} := by
  exact ((IsNormalFineFor.univ U r.fits.small).prod (N.partials r.fits.lt
    r.fits.high.aleph0_lt.le fun _ ↦ r.fits.letters)).congr
    (.of_forall fun z ↦ Set.ext fun c ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨mem_univ _, h⟩⟩)

/-- The measure is fine and normal for the conditions of the second part which have no late
coordinates at z. -/
theorem early_isNormalFineFor :
    IsNormalFineFor U fun z ↦ {x : r.SecondCoordinate | ∀ j ∈ x.dom, j.1 < a z} := by
  exact ((N.prod (IsNormalFineFor.univ U ((mk_ord_toType τ).trans_lt r.below))).partials r.below
    r.fits.high.aleph0_lt.le fun j ↦ r.card_value_lt j.1).congr
    (.of_forall fun z ↦ Set.ext fun x ↦ ⟨fun h j m ↦ (h m).1, fun h j m ↦ ⟨h j m, mem_univ _⟩⟩)

end

/-- The products of the late factors at the points z. -/
def lateParts : UltraproductData U r.cohen.TwoStep fun z ↦ r.LatePart (a z) where
  seen z := {c | c.2.dom ⊆ Iio (a z)}
  sort := r.seen_isNormalFineFor N
  le z := (r.lateName (a z)).le
  refl _ := (r.lateName _).refl
  trans := (r.lateName _).trans
  mono l := .of_forall fun _ _ _ ↦ (r.lateName _).mono l
  dense {z k x y} hk h := ((r.lateName (a z)).initial (r.fits.part (a z))).dense (c := ⟨k, hk⟩)
    fun c l ↦ by
      obtain ⟨k₂, l₂, m, e⟩ := h c.val l c.property
      exact ⟨⟨k₂, m⟩, l₂, e⟩

/-- The residual forcing, as a name over P and the Cohen part. -/
abbrev residual : PosetName r.cohen.TwoStep (∀ z, r.LatePart (a z)) := (r.lateParts N).ultraproduct

/-- The residual forcing is forced to be <τ-directed closed. -/
theorem residual_directedClosed : (r.residual N).IsDirectedClosed τ := by
  have _ (z) : Nonempty (r.LatePart (a z)) := ⟨SmallSupport.empty τ r.low.pos _⟩
  refine (r.lateParts N).ultraproduct_directedClosed r.fits.high.aleph0_lt.le r.below.le
    fun c lt ↦ .of_forall fun z I few f A mono act ↦ ?_
  obtain ⟨w, hw⟩ := r.lateName_directedClosed (a z) I ((lt_succ_iff.mp few).trans_lt lt) f
    (fun i c ↦ A i c.val) (fun i _ _ l ↦ mono i l) fun k i j x y ↦ by
      obtain ⟨k', l, m, i', u, v, w⟩ := act k.val k.property i j x y
      exact ⟨⟨k', m⟩, l, i', u, v, w⟩
  exact ⟨w, fun i k s x ↦ hw i ⟨k, s⟩ x⟩

/-! ### The embedding lifts

Suppose that the embedding given by U lifts to the extension by P and the Cohen part, where Q adds
what is missing. We claim that it lifts to the extension by P and M(β,τ,ξ), after forcing with the
residual forcing and with Q in addition. So let k be a condition with the coordinates c in P and the
Cohen part, x in the second part, p in the residual forcing and q in Q. A condition s of the
iteration lies below the image of k at the point z if its coordinate in P and the Cohen part lies
below the image of (c,q), if its second part extends x, and if the late coordinates of the second
part extend p(z).
-/

/-- The projection of P and the forcing with the residual forcing beside its second part, which
forgets the residual forcing and Q. -/
def forgetResidual (Q : Type u) [Preorder Q] :
    Projection ((r.second.prodName (r.residual N)).TwoStep × Q) r.second.TwoStep where
  toFun k := (k.1.1, k.1.2.1)
  mono _ _ l := ⟨l.1.1, l.1.2.1⟩
  lift k s l :=
    ⟨((s.1, (s.2, k.1.2.2)), k.2), ⟨⟨l.1, l.2, (r.residual N).refl _ _⟩, le_rfl⟩, le_rfl⟩

/-- If the embedding lifts to the extension by P and the Cohen part, after forcing with Q, then it
lifts to the extension by P and M(β,τ,ξ), after forcing with the residual forcing and with Q. -/
def lifting {Q : Type u} [Preorder Q] (A : LiftsWithFactor U r.cohen.TwoStep Q) :
    EmbeddingLifts U (r.forgetResidual N Q) where
  mark k z s := A.mark (k.1.1, k.2) z s.1 ∧ r.second.le s.1 s.2 k.1.2.1 ∧
    (r.lateName (a z)).le s.1 (toSubtype _ s.2) (k.1.2.2 z)
  old h := ⟨A.old h.1, h.2.1⟩
  lower l h := ⟨A.lower l.1 h.1, r.second.trans l.2 (r.second.mono l.1 h.2.1),
    (r.lateName _).trans (PosetName.toSubtype_mono _ l.2) ((r.lateName _).mono l.1 h.2.2)⟩
  possible k := by
    filter_upwards [A.possible (k.1.1, k.2), (r.early_isNormalFineFor N).fine k.1.2.1] with
      z ⟨c, m⟩ e
    have inf := r.low.aleph0_le
    refine ⟨(c, glueOn inf (lateSet (a z)) (k.1.2.2 z) k.1.2.1), m, fun j b h ↦ ?_, ?_⟩
    · have lt := e j (LtPartialFunction.mem_dom_iff_exists.mpr ⟨b, h⟩)
      exact ⟨b, (glueOn_notMem (inf := inf) (not_le.mpr lt)).trans h, (r.sameValue j.1).refl _ _⟩
    rw [toSubtype_glueOn]
    exact (r.lateName _).refl _ _
  mono {k k'} l := by
    filter_upwards [A.mono (show (k'.1.1, k'.2) ≤ (k.1.1, k.2) from ⟨l.1.1, l.2⟩), l.1.2.2] with
      z m g s h
    have low := A.old h.1
    exact ⟨m _ h.1, r.second.trans h.2.1 (r.second.mono low l.1.2.1),
      (r.lateName _).trans h.2.2 ((r.lateName _).mono low g)⟩
  split k f h := by
    -- By normality the early part of the second coordinate of f(z) is the same for almost every z.
    obtain ⟨x, hx⟩ := (r.early_isNormalFineFor N).press
      (fun x z ↦ restrictSupport (lateSet (a z))ᶜ (f z).2 = x) (.of_forall fun z ↦
        ⟨_, fun j m ↦ not_le.mp (restrictSupport_dom _ _ m), rfl⟩)
    obtain ⟨⟨c, q⟩, l, g⟩ := A.split (k.1.1, k.2) (fun z ↦ (f z).1) (h.mono fun _ m ↦ m.1)
    -- The late part of f(z) is corrected such that it extends the residual coordinate of k, as
    -- forced by all conditions.
    have correct (z : Z) : ∃ p : r.LatePart (a z), ((r.lateName (a z)).le (f z).1
        (toSubtype _ (f z).2) (k.1.2.2 z) → (r.lateName (a z)).le (f z).1 p (toSubtype _ (f z).2)) ∧
        (r.lateName (a z)).ForcedByAll p (k.1.2.2 z) := by
      by_cases m : (r.lateName (a z)).le (f z).1 (toSubtype _ (f z).2) (k.1.2.2 z)
      · obtain ⟨p, a, b⟩ := PosetName.supportProd_refines r.low.aleph0_le
          (fun j ↦ r.sameValue_isSymmetric j.val.1) _ _ _ m
        exact ⟨p, fun _ ↦ a, b⟩
      exact ⟨k.1.2.2 z, fun h ↦ (m h).elim, fun _ ↦ (r.lateName _).refl _ _⟩
    choose p hp hall using correct
    -- At one point z we find an extension c₁ of c which forces that x extends the second coordinate
    -- of k.
    obtain ⟨z, ⟨⟨c₁, m⟩, b⟩, ⟨e, d⟩, o⟩ := (((A.possible (c, q)).and g).and
      ((hx.and h).and ((r.early_isNormalFineFor N).fine k.1.2.1))).exists
    have low : c₁ ≤ c := A.old m
    refine ⟨((c₁, (x, p)), q),
      ⟨⟨low.trans l.1, fun j b' h' ↦ ?_, .of_forall fun z ↦ hall z _⟩, l.2⟩, ?_⟩
    · obtain ⟨b'', h'', l''⟩ := d.2.1 j b' h'
      have lt := o j (LtPartialFunction.mem_dom_iff_exists.mpr ⟨b', h'⟩)
      exact ⟨b'', e ▸ lookup_restrict.mpr ⟨not_le.mpr lt, h''⟩, (r.sameValue j.1).mono (b _ m) l''⟩
    filter_upwards [g, h, hx, A.mono (show (c₁, q) ≤ (c, q) from ⟨low, le_rfl⟩)] with
      z g m e mo s n
    have ls := g _ (mo _ n.1)
    refine ⟨ls, PosetName.supportProd_le_of (lateSet (a z)) ((r.lateName _).trans n.2.2
      ((r.lateName _).mono ls (hp z m.2.2))) fun j hj b h ↦ n.2.1 j b ?_⟩
    exact e ▸ lookup_restrict.mpr ⟨hj, h⟩

end MitchellParameters

end TreeProperty
