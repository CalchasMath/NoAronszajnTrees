module

public import NoAronszajn.GoodCardinals.SupremaOfHeights
public import NoAronszajn.PreparedCardinals.LiftedEmbedding

/-!
# An older index beside a bridge

A bridge leads from an older index k to a later one. It is a forcing M(β,τ,θ) which is defined over
the iteration M below the later index, and it stands beside the forcing at the later index, which we
call U in this chapter. In what follows we collect what has to be known about the older index: M has
to be a good base for the bridge, and what has been achieved at k must not be destroyed by all that
comes later, including the bridge.

**The idea.** The iteration M consists of three parts. It begins with P, the iteration below the
older index. Then there is the forcing at k. The rest T of the iteration is one name for a partial
ordering which is directed closed far beyond the cardinals of k. The width β of the bridge is the
width a_s which belongs to a place s of the older index, and the values of its Cohen conditions are
names over P and the preparations of k before the place s.

First we look at M as the base of the bridge. For the good pair (τ,θ) of the bridge we need levels
at which the base factors. Let i ≥ s be a place of k. The steps at k up to the place i have a chain
condition at ξ_i, and all other steps are <ξ_i-closed; the same is true of T. So M is covered by the
product of a <ξ_i-closed partial ordering with one that is ξ_i-Knaster. Hence every prepared
cardinal ξ_i with i ≥ s can serve as a level (`baseAt_of_tail`).

Now we look at the older index in the extension by M, by U and by the bridge. Our theorems about
good pairs and good singular cardinals speak about the forcing at one index with some Cohen subsets
beside it, and they admit one further step which comes after all this. So let us rearrange the
forcing. The Cohen part of the bridge is defined over P and some of the preparations of k. It may
therefore be performed directly after the forcing at k, and we can regard it as additional Cohen
subsets which belong to the place s. Everything else, that is, T, U and the second coordinate of the
bridge, is one name over these, and this is the further step.

Is this step closed in the sense which the theorems require? T and U are, and we use that their
closure exceeds the sizes of the partial orderings over which they are defined. The second
coordinate of the bridge is defined over the Cohen part, and so it is not closed literally, but it
has lower bounds in the generic filter, for fewer than τ requests which are made by P and the
forcing at k (`later_isReadyAt`).

## Main definitions

* `PartialMemory.IndexData.cohenBeside`: the Cohen part of a bridge, beside the forcing at the older
  index.
* `PartialMemory.IndexData.AfterCohenPart.name`: everything after the Cohen part, as one name.
* `PartialMemory.IndexData.Surroundings.later`: this name as the last step after the forcing at the
  older index and the additional Cohen subsets.

## Main results

* `PartialMemory.IndexData.baseAt_of_tail`: at the level ξ_i the iteration below the later index is
  a good base for the bridge.
* `PartialMemory.IndexData.AfterCohenPart.hasBounds`: lower bounds for everything after the Cohen
  part.
* `PartialMemory.IndexData.Surroundings.laterDescription`: the iteration with this last step is the
  same as M followed by U and the bridge.
* `PartialMemory.IndexData.Surroundings.later_isReadyAt`: the last step satisfies the hypotheses of
  the theorems about good pairs and good singular cardinals.
-/

@[expose] public section

open Cardinal Set Order TauCeti.Forcing
open scoped Classical
universe u
noncomputable section

namespace TreeProperty
open Posets Iterations

namespace PartialMemory.IndexData
open CohenByNames FullSupportIteration
variable {K : Type u} [LinearOrder K] [WellFoundedLT K] {N : IndexData K} {P : Type u} [Preorder P]
    [OrderTop P] (few : #P < (N.prep ⊥).a)

/-! ### The base of a bridge

Let T be a name over P and the forcing at the index for a partial ordering which is <ξ_i-directed
closed, and let M be isomorphic to the iteration of these three. The steps up to i form an iteration
over P, and M is covered by the product of this iteration with the term forcings of the other steps
and of T.
-/

/-- Let M be isomorphic to the iteration of P, of the forcing at the index and of T, where T is
forced to be <ξ_i-directed closed, for a prepared cardinal ξ_i. Then M satisfies the hypothesis
`PreparedCardinal.BaseAt` at the level ξ_i, for a forcing whose Cohen conditions have width a_s and
are named over P and the preparations before s, where s ≤ i. -/
theorem baseAt_of_tail (measurable : ∀ j, IsMeasurable (N.prep j).ξ) {s i : N.Place} (hs : s ≤ i)
    {M X : Type u} [Preorder M] {T : PosetName (N.name P few).TwoStep X} (e : M ≃o T.TwoStep)
    {κ : Cardinal.{u}} (hT : T.IsDirectedClosed κ) (hκ : (N.prep i).ξ ≤ κ) :
    PreparedCardinal.BaseAt M (N.Before P s) (N.width s) (N.prep i).ξ :=
  let L := (Surroundings.none N P).alone few
  let cover := (CoveredIteration.trans (coveredByTerms T (hT.refines
    ((N.prep i).high.aleph0_lt.le.trans hκ)) (Projection.refl _))
      (((L.upto i).cover fun k _ ↦ L.canCorrectNames k).congr (.refl _) (N.nameIso P few))).congr
        (.refl _) e
  { wide := (N.width_lt s).trans_le (N.ξ_mono hs)
    few := ((N.card_before_lt few s).trans (N.prep s).below).trans_le (N.ξ_mono hs)
    cover := ⟨_, _, _, _, cover.onto, cover.dense, closed_prod ((BV.closed_of_directed
      hT.fixed).mono hκ) (closed_pi fun k ↦ L.term_isLtClosed
        ((Surroundings.none N P).alone_hasBounds few) (not_le.mp k.property)),
          L.isKnasterAt_of_description measurable (N.onePoint_isKnasterAt P) (L.upto i)⟩ }

/-! ### Everything after the Cohen part of a bridge

Let T be a name over P and the forcing at the index, let M be isomorphic to the iteration of these
three, and let U be an M-name. (In the application M is the iteration below a larger index, and U is
the forcing at that index.) Let M(β,τ,θ) be a bridge over M, where β is the width at a place s, and
where the values of the Cohen conditions are names over P and the preparations before s. Then the
Cohen part of the bridge may be performed directly after the forcing at the first index, and
everything else, that is, T, U and the second coordinate of the bridge, is one name over these.
-/

/-- Additional Cohen subsets beside the forcing at one index. They are subsets of the width a_s
which belongs to the place s, and the values of the conditions are names over P and the preparations
before s. -/
abbrev cohenBeside (s : N.Place) (κ : Cardinal.{u}) :
    PosetName (N.name P few).TwoStep (N.Cohen P s κ) :=
  (cohenPoset (N.width s) (Projection.refl _) (Idx κ)).pull (N.nameToLine P few (.Iio s))

section
variable {s : N.Place} {τ θ : Cardinal.{u}} {M X Y : Type u} [Preorder M]
    {T : PosetName (N.name P few).TwoStep X} (e : M ≃o T.TwoStep) (U : PosetName M Y)
    {π : Projection M (N.Before P s)} (r : MitchellParameters π (N.width s) τ θ)
    (same : ∀ m, π m = N.nameToLine P few (.Iio s) (e m).1)

namespace AfterCohenPart

/-- We forget the Cohen conditions, and obtain a projection to M. -/
def toM : Projection (T.pull (cohenBeside few s θ).fst).TwoStep M :=
  (T.mapFirst _).comp (projectionOfIso e.symm)

include same in
/-- Over M the Cohen conditions are compared in the same way as over P and the forcing at the index.
-/
theorem cohen_le_iff (w) (x : X) (c c') : r.cohen.le (e.symm (w, x)) c c' ↔
    (cohenBeside few s θ).le w c c' :=
  PosetName.le_congr (cohenPoset (N.width s) (Projection.refl _) (Idx θ)) ((same _).trans
    (congrArg (fun z : T.TwoStep ↦ N.nameToLine P few (.Iio s) z.1) (e.apply_symm_apply (w, x))))

/-- The projection to M and the Cohen part. -/
def toHead : Projection (T.pull (cohenBeside few s θ).fst).TwoStep r.cohen.TwoStep where
  toFun x := (e.symm (x.1.1, x.2), x.1.2)
  mono _ _ l := ⟨e.symm.monotone ⟨l.1.1, l.2⟩, (cohen_le_iff few e r same _ _ _ _).mpr l.1.2⟩
  lift := by
    rintro x ⟨m, c⟩ ⟨l, k⟩
    have l := e.le_symm_apply.mp l
    refine ⟨(((e m).1, c), (e m).2), ⟨⟨l.1, ?_⟩, l.2⟩, (e.symm_apply_apply m).le,
      PosetName.refl _ _ _⟩
    refine (cohen_le_iff few e r same _ (e m).2 _ _).mp ?_
    exact (PosetName.le_congr r.cohen (e.symm_apply_apply m)).mpr k

/-- Everything after the Cohen part, as one name: first T, and then U and the second coordinate. -/
abbrev name : PosetName (cohenBeside few s θ).TwoStep (X × (Y × r.SecondCoordinate)) :=
  twoStep (T.pull (cohenBeside few s θ).fst) ((U.pull (toM few e)).prodName
    (r.second.pull (toHead few e r same)))

/-- P and the forcing at the index, the Cohen part, and everything else, one after the other, are
the same as M followed by U with the bridge beside it. -/
def iso : (name few e U r same).TwoStep ≃o (U.prodName r.forcing).TwoStep where
  toFun z := (e.symm (z.1.1, z.2.1), (z.2.2.1, (z.1.2, z.2.2.2)))
  invFun y := (((e y.1).1, y.2.2.1), ((e y.1).2, (y.2.1, y.2.2.2)))
  left_inv z := congrArg (fun x : T.TwoStep ↦ (show (name few e U r same).TwoStep
    from ((x.1, z.1.2), (x.2, z.2.2)))) (e.apply_symm_apply (z.1.1, z.2.1))
  right_inv y := Prod.ext (e.symm_apply_apply y.1) rfl
  map_rel_iff' {z z'} := by
    constructor
    · rintro ⟨l, k, c, d⟩
      have l := e.symm.le_iff_le.mp l
      exact ⟨⟨l.1, (cohen_le_iff few e r same _ _ _ _).mp c⟩, l.2, k, d⟩
    rintro ⟨⟨l, c⟩, k, k', d⟩
    exact ⟨e.symm.monotone ⟨l, k⟩, k', (cohen_le_iff few e r same _ _ _ _).mpr c, d⟩

variable {k₁ k₂ : Cardinal.{u}} {B : Type u} [Preorder B] (h : Projection (N.name P few).TwoStep B)
    (hT : T.IsDirectedClosed k₁) (hU : U.IsDirectedClosed k₂)

/-- The projection of M to a factor of P and the forcing at the index. -/
abbrev down : Projection M B := (projectionOfIso e).comp (T.fst.comp h)

/-- The projection of (w,x) depends only on w. -/
theorem down_symm (w) (x : X) : down few e h (e.symm (w, x)) = h w :=
  congrArg (fun z : T.TwoStep ↦ h z.1) (e.apply_symm_apply (w, x))

include hT hU

/-- Let T be forced to be <k₁-directed closed, and let U be forced to be <k₂-directed closed, where
k₁ and k₂ are at least τ and larger than the sizes of the partial orderings over which T and U are
defined. Then everything after the Cohen part has lower bounds in the generic filter, for fewer than
τ requests over a factor of P and the forcing at the index. -/
theorem hasBounds (l₁ : τ ≤ k₁) (l₂ : τ ≤ k₂) (f₁ : #(N.name P few).TwoStep < k₁) (f₂ : #M < k₂) :
    HasLowerBoundsInFilter τ ((cohenBeside few s θ).fst.comp h) (name few e U r same) :=
  (((hT.hasLowerBoundsInFilter (r.low.aleph0_le.trans l₁) f₁ h).mono l₁).pull _ fun _ ↦ rfl).after
    ((((hU.hasLowerBoundsInFilter (r.low.aleph0_le.trans l₂) f₂ (down few e h)).mono l₂).pull
      (toM few e) fun x ↦ (down_symm few e h x.1.1 x.2).symm).two
        ((r.second_hasLowerBoundsInFilter (down few e h)).pull (toHead few e r same)
          fun x ↦ (down_symm few e h x.1.1 x.2).symm))

/-- If T and U are forced to be directed closed for infinite cardinals, then names for conditions
can be corrected. -/
theorem canCorrectNames (i₁ : ℵ₀ ≤ k₁) (i₂ : ℵ₀ ≤ k₂) : (name few e U r same).CanCorrectNames :=
  refines_after ((hT.refines i₁).pull _) (((hU.refines i₂).pull _).both (r.second_refines.pull _))

end AfterCohenPart

/-! ### The iteration of the older index with its last step

The forcing at the older index, with θ many additional Cohen subsets beside it, belongs to the
iterations with surroundings which we have studied, and the name of the last section can be taken as
the last step after it. In this way we obtain an iteration which gives the same extension as M
followed by U and the bridge, and the theorems about one index apply to it.
-/

namespace Surroundings

/-- The forcing at one index with these Cohen subsets as its only surroundings. -/
def withCohen (N : IndexData K) (P : Type u) [Preorder P] [OrderTop P] (s : N.Place)
    (κ : Cardinal.{u}) (many : κ.IsInaccessible ∧ (N.prep s).ξ ≤ κ) : N.Surroundings P :=
  { none N P with
    seat := s
    κ := κ
    many := .inr many }

variable (many : θ.IsInaccessible ∧ (N.prep s).ξ ≤ θ)

/-- P with the forcing at the index and the additional Cohen part describes the iteration of the
steps. -/
def withCohenDescription : ((withCohen N P s θ many).iteration few).Description univ
    (cohenBeside few s θ).TwoStep :=
  let S := withCohen N P s θ many
  (((Description.start _ (S.nil few)).twoStep (S.ownDescription few) fun _ _ h ↦ h).twoStep
    (.single (S.nil few) (.cohen ⊤) (f := id) Function.surjective_id fun w q _ _ ↦
      PosetName.le_congr (cohenPoset (N.width s) (Projection.refl _) (Idx θ))
        (S.nameToLine_own few (.Iio s) w q)) (by
      rintro _ rfl (h | h)
      exacts [h, h.2 rfl])).grow fun
        | .beside, _ => fun _ _ _ ↦ le_rfl
        | .cohen ⊤, h => (h (.inr rfl)).elim
        | .line _, h | .cohen (_ : N.Height), h | .second _, h =>
          (h (.inl (.inr ⟨by simp, by simp⟩))).elim

variable {κ₁ κ₂ : Cardinal.{u}} (hT : T.IsDirectedClosed κ₁) (hU : U.IsDirectedClosed κ₂)
    (i₁ : τ ≤ κ₁) (i₂ : τ ≤ κ₂) (x₀ : X) (y₀ : Y)

/-- T, U and the second coordinate of the bridge as one last step. -/
def later : (withCohen N P s θ many).Continuation few where
  Z := X × (Y × r.SecondCoordinate)
  name := (AfterCohenPart.name few e U r same).pull (withCohenDescription few many).restrict
  default := (x₀, (y₀, r.largestSecond))
  refines := (AfterCohenPart.canCorrectNames few e U r same hT hU (r.low.aleph0_le.trans i₁)
    (r.low.aleph0_le.trans i₂)).pull _

/-- M, followed by U and the bridge, describes the iteration of all steps. -/
def laterDescription : (later few e U r same many hT hU i₁ i₂ x₀ y₀).iteration.Description univ
    (U.prodName r.forcing).TwoStep :=
  ((withCohenDescription few many).snocAll _).map (AfterCohenPart.iso few e U r same)

/-- Let the closure of T and of U exceed the sizes of the partial orderings over which they are
defined. Then the last step satisfies the hypotheses of the theorem on suprema of heights, for every
μ ≤ τ above ξ_s. -/
theorem later_isReadyAt {μ χ : Cardinal.{u}} (big : χ.IsInaccessible) (hs : (N.prep s).ξ < μ)
    (hμ : μ ≤ τ) (hθ : θ < χ) (hX : #X < χ) (hY : #Y < χ) (f₁ : #(N.name P few).TwoStep < κ₁)
    (f₂ : #M < κ₂) :
    (later few e U r same many hT hU i₁ i₂ x₀ y₀).IsReadyAt μ χ where
  seat := hs
  coordinates := hθ
  small := (mk_punit.trans_lt (N.one_lt ⊥)).le
  thin := N.onePoint_isKnasterAt P
  closed _ _ _ _ _ _ := ⟨⟨⟩, fun _ _ _ ↦ le_rfl⟩
  size := by
    change #(X × (Y × r.SecondCoordinate)) < χ
    rw [mk_prod, mk_prod, lift_id, lift_id, lift_id, lift_id]
    exact mul_lt_of_lt big.aleph0_lt.le hX (mul_lt_of_lt big.aleph0_lt.le hY
      (r.card_second_le.trans_lt hθ))
  bounds := ((AfterCohenPart.hasBounds few e U r same (N.nameToLine P few isLowerSet_univ) hT hU i₁
    i₂ f₁ f₂).mono hμ).pull (withCohenDescription few many).restrict fun x ↦
      ((withCohen N P s θ many).nameToLine_own few isLowerSet_univ x.1 x.2).symm

end Surroundings

end

end PartialMemory.IndexData

end TreeProperty
