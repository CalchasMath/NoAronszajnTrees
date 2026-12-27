module

public import NoAronszajn.PreparedCardinals.LiftedEmbedding
public import NoAronszajn.PreparedCardinals.LiftingThroughAPreparation

/-!
# The two principles at a prepared cardinal

Let ξ be a cardinal which has been prepared over a small partial ordering M, as in
PreparedCardinals/PreparationOfACardinal, and let R = M(β,τ,ξ) be a Mitchell-type forcing over M. In
this chapter we complete the proof that the two principles behind a good pair, the tree property for
systems and coherent choices, hold at (τ,ξ) after we have forced with R, no matter what is forced
later. There are certain limits for the later forcings, and we show that they are generous: among
other things, forcings of the same kind for smaller and for larger cardinals are allowed.

According to PreparedCardinals/LiftedEmbedding there are three places for other forcings. An M-name
S may stand beside everything else. A Cohen part LC may stand beside the preparation. And there may
be a name Q which is defined over the preparation and over LC. For Q we demand that it has lower
bounds for requests which do not depend on LC, and then it is absorbed by the preparation. For S and
LC the hypotheses are about partial orderings Λ and K of the ground model by which they are
presented. It is the purpose of this chapter to find partial orderings which satisfy them.

**The idea.** The hypotheses on Λ are of two kinds. On the one hand Λ is a companion, which means
that it splits at every level into a closed and a Knaster part, and that its conditions have
restrictions to small sets of coordinates. On the other hand an embedding with critical point ξ has
to lift to the extension by Λ after we have forced with some partial ordering Λ'. On the way back
from the extension by Λ' we treat Λ' like Λ. So Λ' has to be a companion as well.

We put this into one definition. Let G be a property of partial orderings. Say that Λ *lifts within*
G if Λ has the property G, and if every embedding lifts to the extension by Λ after forcing with
some partial ordering which has the property G, too. If G is preserved by products of few factors,
then the same is true for this property. So it is sufficient to look at the factors. A partial
ordering with fewer than ξ elements is not moved by the embedding, and we need no Λ'. For a Cohen
forcing with any number of coordinates, Λ' is a Cohen forcing with other coordinates and with the
same values and supports. And the conditions of a Mitchell-type forcing for a smaller cardinal, in
uniform comparison, form a partial ordering with fewer than ξ elements.

The upshot is `PartialMemory.Preparation.principles_of_presentation`. In the applications M is the
initial part of the global iteration which comes before the preparation of ξ, S consists of what
stands beside it, for example of the forcings for smaller cardinals, LC is a product of Cohen parts,
and Q consists of the steps which follow. See GoodCardinals/SeenFromOnePlace. The same theorem is
used for a forcing R which joins an older index of the iteration to a later one.

## Main definitions

* `PreparedCardinal.LiftsWithin`: a partial ordering has a property G, and embeddings lift after
  forcing with a partial ordering which has the property G.
* `PartialMemory.Preparation.Companion`: what we need of a partial ordering of the ground model
  which stands beside the preparation and the forcing R.
* `PartialMemory.Preparation.ClosedCompanion`: what we need of a partial ordering which presents a
  Cohen part beside the preparation.

## Main results

* `PartialMemory.Preparation.Companion.small`, `PartialMemory.Preparation.Companion.cohen`,
  `PartialMemory.Preparation.Companion.mitchell`, `PartialMemory.Preparation.Companion.prod`,
  `PartialMemory.Preparation.Companion.pi`: small partial orderings, Cohen forcings, Mitchell-type
  forcings, and products.
* `PartialMemory.Preparation.closedCompanion_cohen`: products of fewer than a Cohen forcings whose
  width is at least a.
* `PartialMemory.Preparation.principles_of_presentation`: the tree property for systems and coherent
  choices at (τ,ξ).
-/

@[expose] public section

open Cardinal Set Order TauCeti.Forcing
universe u
noncomputable section

namespace TreeProperty
open Posets Iterations LaterName PreparedCardinal CohenByNames PartialFunctions
open BV (closed_of_directed)

/-! ### Liftings after forcing with partial orderings of a given kind -/

section
variable {θ : Cardinal.{u}} {G : ∀ (S : Type u) [Preorder S], Prop}

/-- Say that S lifts within G if S has the property G, and if every embedding with critical point θ
which is given by a measure lifts to the extension by S after forcing with some partial ordering
which has the property G as well. -/
def PreparedCardinal.LiftsWithin (G : ∀ (S : Type u) [Preorder S], Prop) (θ : Cardinal.{u})
    (S : Type u) [Preorder S] : Prop :=
  G S ∧ ∀ {Z : Type u} (U : Measure θ Z), ∃ (N : Type u) (_ : Preorder N),
    G N ∧ Nonempty (LiftsWithFactor U S N)

/-- This is preserved by full products of fewer than θ factors, if the same is true for the property
G. -/
theorem PreparedCardinal.LiftsWithin.pi {K : Type u} {S : K → Type u} [∀ k, Preorder (S k)]
    (few : #K < θ) (h : ∀ k, LiftsWithin G θ (S k))
    (p : ∀ {A : K → Type u} [∀ k, Preorder (A k)], (∀ k, G (A k)) → G (∀ k, A k)) :
    LiftsWithin G θ (∀ k, S k) :=
  ⟨p fun k ↦ (h k).1, fun U ↦ by
    choose N _ g T using fun k ↦ (h k).2 U
    exact ⟨∀ k, N k, inferInstance, p g, ⟨.pi few fun k ↦ (T k).some⟩⟩⟩

end

namespace PartialMemory.Preparation
variable (N : Preparation.{u}) {τ : Cardinal.{u}}

/-! ### Companions

Let b < a < ξ be the cardinals on which the preparation of ξ depends. The supports of the conditions
of a companion have to be smaller than b, because it is the Cohen subsets of b which choose between
the labels in the branch lemma. A Cohen part over which the later forcing is defined has to be
<a-closed, because M with the preparation is covered by the product of a <a-closed partial ordering
and one with the a-chain condition.
-/

section
variable (𝔟 : Levels τ) {S S' : Type u} [Preorder S] [Preorder S']

/-- What we need of a partial ordering of the ground model which stands beside the preparation of ξ
and the forcing M(β,τ,ξ): it is a companion in the sense of `IsCompanion`, and every embedding with
critical point ξ lifts after forcing with another companion. -/
def Companion (S : Type u) [Preorder S] : Prop := LiftsWithin (IsCompanion 𝔟 N.b N.ξ) N.ξ S

namespace Companion
variable {N 𝔟}

/-- A partial ordering with fewer than ξ elements which splits at all levels is a companion. -/
theorem small [Nonempty S] (few : #S < N.ξ) (h : ∀ b ∈ 𝔟.set, SplitsAt b S) : N.Companion 𝔟 S :=
  have one := one_lt_aleph0.trans N.high.aleph0_lt
  have all {S : Type u} [Preorder S] [Nonempty S] (few : #S < N.ξ)
      (h : ∀ b ∈ 𝔟.set, SplitsAt b S) : IsCompanion 𝔟 N.b N.ξ S :=
    ⟨N.high, N.reg, N.b_lt, inferInstance, h, .small one few, ⟨.ofSmall N.reg.pos few⟩⟩
  ⟨all few h, fun U ↦ ⟨PUnit, inferInstance, all (mk_punit.trans_lt one) fun b hb ↦
    have one := one_lt_aleph0.trans (𝔟.high b hb).aleph0_lt
    .of_knaster (.small one (mk_punit.trans_lt one)), ⟨.small U few⟩⟩⟩

/-- In particular this is true of the partial ordering with one element. -/
theorem unit : N.Companion 𝔟 PUnit.{u+1} :=
  small (mk_punit.trans_lt (one_lt_aleph0.trans N.high.aleph0_lt)) fun b hb ↦
    have one := one_lt_aleph0.trans (𝔟.high b hb).aleph0_lt
    .of_knaster (.small one (mk_punit.trans_lt one))

/-- The product of two companions is a companion. -/
theorem prod (h : N.Companion 𝔟 S) (h' : N.Companion 𝔟 S') : N.Companion 𝔟 (S × S') :=
  ⟨h.1.prod h'.1, fun U ↦
    let ⟨A, _, g, ⟨T⟩⟩ := h.2 U
    let ⟨A', _, g', ⟨T'⟩⟩ := h'.2 U
    ⟨A × A', inferInstance, g.prod g', ⟨T.prod T'⟩⟩⟩

/-- So is the full product of a family of companions, if their number is less than b and less than
every level. -/
theorem pi {K : Type u} {S : K → Type u} [∀ k, Preorder (S k)] (few : #K < N.b)
    (levels : ∀ b ∈ 𝔟.set, #K < b) (h : ∀ k, N.Companion 𝔟 (S k)) : N.Companion 𝔟 (∀ k, S k) :=
  LiftsWithin.pi (few.trans N.b_lt) h fun h ↦
    { high := N.high
      reg := N.reg
      lt := N.b_lt
      point := have _ (k) := (h k).point; inferInstance
      splits := fun b hb ↦ .pi (𝔟.high b hb).isRegular (levels b hb) fun k ↦ (h k).splits b hb
      thin := .family N.high.isRegular (few.trans N.b_lt) fun k ↦ (h k).thin
      words := ⟨.pi (fun k ↦ (h k).words.some) N.high N.reg N.b_lt.le few⟩ }

/-- The Cohen forcing Fn(I,A,<w) of a regular width w ≤ b is a companion if every level is at most
w, or greater than w and than the size of A, and if A has fewer than ξ elements. There may be any
number of coordinates. -/
theorem cohen {w : Cardinal.{u}} {A : Type u} (reg : w.IsRegular) (le : w ≤ N.b) (few : #A < N.ξ)
    (h : ∀ b ∈ 𝔟.set, b ≤ w ∨ w < b ∧ #A < b) (I : Type u) : N.Companion 𝔟 (Fn w I A) :=
  have all (I : Type u) : IsCompanion 𝔟 N.b N.ξ (Fn w I A) :=
    { high := N.high
      reg := N.reg
      lt := N.b_lt
      point := ⟨.empty w reg.pos _⟩
      splits := fun b hb ↦ (h b hb).elim (fun l ↦ .closed (𝔟.high b hb).aleph0_lt.le
        ((LtPartialFunction.isLtClosed reg).mono l)) fun l ↦
          .of_knaster (fn_knaster reg.aleph0_le l.1 l.2 I)
      thin := fn_knaster reg.aleph0_le (le.trans_lt N.b_lt) few I
      words := ⟨(Restrictions.ofSupports N.high reg.aleph0_le fun _ ↦ few).grows le⟩ }
  ⟨all I, fun U ↦ ⟨_, inferInstance, all _,
    ⟨NewCohenConditions.jointFn U few reg.aleph0_le (le.trans_lt N.b_lt) I⟩⟩⟩

/-- A Mitchell-type forcing M(β',τ',θ') with θ' < ξ, whose conditions are compared uniformly, is a
companion if for every level b we have b ≤ β', or θ' ≤ b, or β' < b ≤ τ', where in the last case V
has fewer than b elements. (The values of the Cohen conditions are V-names.) In this case the Cohen
part is b-Knaster, and the second coordinate is <b-closed. -/
theorem mitchell {P V : Type u} [Preorder P] [Preorder V] {π : Projection P V}
    {β' τ' θ' : Cardinal.{u}} (r : MitchellParameters π β' τ' θ') (below : θ' < N.ξ)
    (h : ∀ b ∈ 𝔟.set, b ≤ β' ∨ θ' ≤ b ∨ β' < b ∧ #V < b ∧ b ≤ τ') :
    N.Companion 𝔟 r.UniformCondition :=
  have _ : Nonempty r.UniformCondition := ⟨r.largest⟩
  small (r.card_condition_le.trans_lt below) fun b hb ↦ by
    have big := 𝔟.high b hb
    have inf := big.aleph0_lt.le
    rcases h b hb with h | h | ⟨lt, few, le⟩
    · exact .closed inf (r.uniform_isLtClosed.mono h)
    · exact .of_knaster (r.uniform_isKnasterAt.grows h)
    exact .prod (.of_knaster (fn_knaster r.fits.reg.aleph0_le lt (letters big.isStrongLimit few) _))
      (.closed inf (r.second_isLtClosed.mono le)) inf

end Companion

end

/-- What we need of a partial ordering of the ground model which presents a Cohen part beside the
preparation of ξ: it is not empty, <a-closed and ξ-Knaster, and every embedding with critical point
ξ lifts after forcing with a partial ordering which has these properties, too. -/
def ClosedCompanion (K : Type u) [Preorder K] : Prop :=
  LiftsWithin (IsClosedBeside N.a N.ξ) N.ξ K

/-- This is true of the full product of fewer than a Cohen forcings of a regular width w, where
a ≤ w < ξ. -/
theorem closedCompanion_cohen {J : Type u} (few : #J < N.a) {w : Cardinal.{u}} (reg : w.IsRegular)
    (le : N.a ≤ w) (lt : w < N.ξ) {A : Type u} (small : #A < N.ξ) (I : J → Type u) :
    N.ClosedCompanion (∀ j, Fn w (I j) A) :=
  have all (I : Type u) : IsClosedBeside N.a N.ξ (Fn w I A) :=
    ⟨⟨.empty w reg.pos _⟩, (LtPartialFunction.isLtClosed reg).mono le,
      fn_knaster reg.aleph0_le lt small I⟩
  LiftsWithin.pi (few.trans N.below) (fun j ↦ ⟨all _, fun U ↦ ⟨_, inferInstance, all _,
    ⟨NewCohenConditions.jointFn U small reg.aleph0_le lt (I j)⟩⟩⟩) fun h ↦
      ⟨have _ (j) := (h j).1; inferInstance, closed_pi fun j ↦ (h j).2.1,
        .family N.high.isRegular (few.trans N.below) fun j ↦ (h j).2.2⟩

/-! ### The theorem

Now we collect everything that is needed for the theorem of PreparedCardinals/LiftedEmbedding. By
PreparedCardinals/LiftingThroughAPreparation there is an embedding which lifts to the extension by
M, the preparation and Q, where the conditions of Q are compared uniformly for all conditions of LC.
It also lifts to the extensions by the other parts of the forcing. The binary sequences for the
branch lemma come from the Cohen subsets of b which are added by the preparation.
-/

variable {M V Y Y₀ D K Λ : Type u} [Preorder M] [OrderTop M] [Preorder V] [Preorder K] [Preorder Λ]
    {π : Projection M V} {β χ : Cardinal.{u}}

/-- The projection from the preparation to its Cohen subsets. -/
def toCohenSubsets (few : #M < N.a) : Projection (N.name M).TwoStep
    (CohenTwoStep N.b (Projection.refl M) (Idx N.ξ)) :=
  (projectionOfIso (UniformIteration.nameIso (T := N.iteration)).symm).comp
    ⟨cohenPart few, fun _ _ l ↦ (cohenPart_le_iff few).mpr
      (UniformIteration.restrict_mono isClosed_cohenSet l), fun p _ h ↦
      let ⟨q, l, e, _⟩ := exists_cohenPart_eq few p h; ⟨q, l, e.le⟩⟩

/-- The two principles at a prepared cardinal. Let N be the preparation of ξ, and let M have fewer
than b elements, where N is <b-directed closed. Suppose that the function which belongs to N
anticipates all sets of size less than χ, where χ > ξ is a strong limit cardinal. Let R = M(β,τ,ξ)
be defined over M, where τ ≤ b, let 𝔟 be a set of levels for τ, and let M satisfy `BaseAt` at every
level. Let the M-name S be presented by a companion Λ, and let the M-name LC have a largest
condition and be presented by a partial ordering K as in `ClosedCompanion`. Finally, let Q be a name
over M, the preparation and LC for a partial ordering with fewer than χ elements which has lower
bounds for fewer than ξ requests which do not depend on LC. Then the iteration of M with the
preparation and LC, in which Q, R and S stand beside each other, has the tree property for systems
and coherent choices at (τ,ξ). -/
theorem principles_of_presentation (few : #M < N.b) (lim : χ.IsStrongLimit) (below : N.ξ < χ)
    (super : N.f.AnticipatesBelow χ) (r : MitchellParameters π β τ N.ξ) (low : τ ≤ N.b)
    {𝔟 : Levels τ} (base : ∀ b ∈ 𝔟.set, BaseAt M V β b) {S : PosetName M Y}
    (l₂ : GroundPresentation S Λ) (hΛ : N.Companion 𝔟 Λ) {LC : PosetName M Y₀}
    (l₁ : GroundPresentation LC K) (hK : N.ClosedCompanion K) (y₀ : Y₀)
    (top : ∀ m y, LC.le m y y₀) (Q : PosetName ((N.name M).prodName LC).TwoStep D)
    (bounds : HasLowerBounds N.ξ ((N.name M).forget LC) Q) (q₀ : D) (small : #D < χ) :
    TreePropertyForSystems (Whole r S Q) τ N.ξ ∧ CoherentChoicesAt (Whole r S Q) τ N.ξ := by
  have inf := N.high.aleph0_lt.le
  have few' : #M < N.a := few.trans N.lt
  have m := IsMeasurable.of_anticipatesBelow N.high below super
  let _ : OrderTop ((N.name M).prodName LC).TwoStep := {
    top := (⊤, (N.forcing.largest, y₀))
    le_top := fun _ ↦ ⟨le_top, N.forcing.le_largest (Projection.refl M) _ _, top _ _⟩ }
  have _ : Nonempty D := ⟨q₀⟩
  -- We compare Q uniformly for all conditions of LC. Over M and the preparation it is forced to be
  -- <ξ-directed closed. By the lifting theorem for the preparation there is a measure U for ξ such
  -- that the embedding given by U lifts to the extension by M, the preparation and Q, where we have
  -- to add a tail L and new Cohen conditions.
  obtain ⟨Z₀, U, pt, _, ⟨pts, -, -⟩, J, Lab, L, ⟨lab₀⟩, cL, ⟨lift⟩⟩ :=
    N.exists_lifting few' lim super (E := PUnit.{u+1}) (uniformAlong Q ((N.name M).forget LC))
      (UniformComparison.of_hasLowerBounds inf bounds).closed small
        (mk_punit.trans_lt (one_lt_aleph0.trans (N.high.aleph0_lt.trans below)))
  let up : Projection (L.TwoStep × Fn N.b J (BitName M)) (L.prodName (cohenPoset N.b
      ((uniformAlong Q ((N.name M).forget LC)).fst.comp (N.name M).fst) J)).TwoStep := {
    toFun x := (x.1.1, (x.1.2, x.2))
    mono _ _ l := ⟨l.1.1, l.1.2, (cohenPresentation N.reg.aleph0_le _ J).mono l.2 _⟩
    lift := by
      rintro ⟨⟨x, l⟩, q⟩ ⟨x', l', q'⟩ ⟨h₁, h₂, h₃⟩
      obtain ⟨q₁, k, e⟩ := (cohenPresentation N.reg.aleph0_le _ J).lift h₃
      exact ⟨((x', l'), q₁), ⟨⟨h₁, h₂⟩, k⟩, le_rfl, L.refl _ _, e⟩ }
  -- It also lifts to the extensions by the Cohen part of R, by K and by Λ.
  obtain ⟨K', _, hK', ⟨col⟩⟩ := hK.2 U
  obtain ⟨Λ', _, hΛ', ⟨side⟩⟩ := hΛ.2 U
  let G := liftingOfParts r _ L pts (few'.trans N.below) (lift.above up)
    (joint (Idx N.ξ) U r.fits.small r.fits.letters r.fits.reg.aleph0_le r.fits.lt) col side
  have hE : IsCompanion 𝔟 N.b N.ξ (Λ' × (Fn N.b J (BitName M) × Ask β V U (Idx N.ξ))) :=
    hΛ'.prod ((Companion.cohen N.reg le_rfl ((letters N.base.isStrongLimit few').trans N.below)
      (fun b hb ↦ .inl ((𝔟.le b hb).trans low)) J).1.prod
        (Companion.cohen r.fits.reg (r.lt.le.trans low) r.fits.letters (fun b hb ↦
          .inr ⟨(base b hb).wide, letters (𝔟.high b hb).isStrongLimit (base b hb).few⟩) _).1)
  obtain ⟨strings⟩ := exists_binarySequences (N.toCohenSubsets few') N.reg N.b_lt
  exact principles_of_lifting r Q l₁ l₂ pts L m.isWeaklyCompact low N.lt N.base.isRegular N.below.le
    ((N.name_directedClosed few').mono low) (N.chainCondition few' m) (N.cover few')
    (N.stageTerms_isLtClosed few') (N.cohenPartOver_chainCondition few') strings
    (card_address_lt N.base N.lt (letters N.base.isStrongLimit few')) hK.1 hK' hΛ.1 hE base bounds
    cL lab₀ G

end PartialMemory.Preparation

end TreeProperty
