module

public import NoAronszajn.GlobalIteration.ForcingAtAnIndex

/-!
# Factoring the forcing at a prepared cardinal

Many cardinals are collapsed by the forcing at one index, but θ and the heights have to remain
regular. Let ξ_j be one of these cardinals. The usual way to see that ξ_j is preserved is Easton's
argument: one writes the forcing as the product of a <ξ_j-closed partial ordering and of one which
has the ξ_j-c.c. In this chapter we show that this is possible at every place j, up to a projection.
We shall need the result again and again, not only for the regularity of ξ_j. For example, in the
argument for good singular cardinals the forcing has to factor at cofinally many cardinals below a
singular one.

**The idea.** In GlobalIteration/ForcingAtAnIndex we have assigned a place to every step. Let C be a
partial ordering which describes the steps whose place is at most j. The iteration is covered by the
product of C with the term forcings of all other steps (GlobalIteration/RearrangingTheSteps), and
these are <ξ_j-closed because the places of the other steps come after j. It remains to show that C
has the ξ_j-c.c. We divide C into P with the preparations up to j, and into what stands *beside*
these preparations: the second coordinates of the forcings for the heights up to j, the Cohen parts
whose width belongs to a place up to j, and the partial ordering in the surroundings. P with the
preparations up to j has at most ξ_j elements, and it has the ξ_j-c.c. because ξ_j carries a normal
measure. Every step beside it has a term forcing which is ξ_j-Knaster, and there are only few such
steps. As ξ_j is weakly compact, the chain condition passes to the product.

One point needs care. A step beside the preparations up to j may see a Cohen part, and so it is not
literally defined over P and the preparations. For this reason we compare all conditions uniformly
at first. Then every step sees only P and the preparations before its place, and the steps beside
form a product. Since the actual comparison is weaker than the uniform one, the iteration with
uniform comparison projects to the iteration in which we are interested, and the result passes to
the latter.

We prove slightly more. The forcing at the index may have surroundings, and it may be followed by
one more step. In the applications the latter is everything which comes after the forcing at the
index, if we look at it from a later stage of the global iteration. Moreover, there may be another
partial ordering beside the whole iteration, if it has the ξ_j-c.c.

At the end of the chapter we suppose that nothing but one partial ordering stands beside the forcing
at the index, and we describe the iteration of all steps by the corresponding names over P.

## Main definitions

* `PartialMemory.IndexData.HasLargeCardinals`: the large cardinals which we need at an index.
* `PartialMemory.IndexData.Surroundings.Continuation.uniform`: the iteration of all steps, where the
  conditions are compared uniformly.
* `PartialMemory.IndexData.Surroundings.Continuation.uniformUpto`: the steps up to a place, as P
  with the preparations and a name for what stands beside them.
* `PartialMemory.IndexData.Surroundings.Continuation.upto`: the steps up to a place, with respect to
  the actual comparison.
* `PartialMemory.IndexData.Surroundings.withForcing`: one partial ordering beside the forcing at an
  index.

## Main results

* `PartialMemory.IndexData.isKnasterAt_upto`: P with the preparations up to j is ξ_j-Knaster.
* `PartialMemory.IndexData.Surroundings.Continuation.isKnasterAt_of_description`: so are all steps
  up to j together.
* `PartialMemory.IndexData.Surroundings.Continuation.factorsBeside`: the iteration factors at ξ_j.
* `PartialMemory.IndexData.Surroundings.Continuation.isRegular`: ξ_j remains regular.
* `PartialMemory.IndexData.Surroundings.aloneDescription`: the iteration of all steps is described
  by the forcing at the index with one partial ordering beside it.
-/

@[expose] public section

open Cardinal Set Order TauCeti.Forcing
open scoped Classical
universe u
noncomputable section

namespace TreeProperty

/-- The term forcing for a full product of fewer than κ names is κ-Knaster, if this is true for the
factors. -/
theorem Iterations.PosetName.all_isKnasterAt {κ : Cardinal.{u}} {C J : Type u} [Preorder C]
    {Y : J → Type u} {R : ∀ j, PosetName C (Y j)} (reg : κ.IsRegular) (few : #J < κ)
    (h : ∀ j, Posets.IsKnasterAt κ (R j).TermForcing) :
    Posets.IsKnasterAt κ (Iterations.PosetName.all R).TermForcing :=
  (Posets.IsKnasterAt.family reg few h).pull (fun x j ↦ ⟨x.val j⟩) fun _ _ ⟨z, a, b⟩ ↦
    ⟨⟨fun j ↦ (z j).val⟩, fun p j ↦ a j p, fun p j ↦ b j p⟩

namespace PartialMemory.IndexData
open Posets Iterations CohenByNames FullSupportIteration
open BV (closed_of_directed)
variable {K : Type u} [LinearOrder K] [WellFoundedLT K] {N : IndexData K} {P : Type u} [Preorder P]
    [OrderTop P]

/-! ### The large cardinals at an index

Let χ be an inaccessible cardinal above all cardinals of the index. In the applications χ is the
Vopěnka cardinal. The functions which belong to the preparations anticipate all sets of size less
than χ. In particular every prepared cardinal is measurable. In this chapter only the measurability
is used.
-/

/-- The large cardinals at an index. The cardinal χ is inaccessible and larger than all prepared
cardinals, and the functions which belong to the preparations anticipate all sets of size less than
χ. -/
structure HasLargeCardinals (N : IndexData K) (χ : Cardinal.{u}) : Prop where
  high : χ.IsInaccessible
  below : ∀ j, (N.prep j).ξ < χ
  super : ∀ j, (N.prep j).f.AnticipatesBelow χ

omit [WellFoundedLT K] in
/-- The prepared cardinals are larger than 1. -/
theorem one_lt (N : IndexData K) (j : N.Place) : 1 < (N.prep j).ξ :=
  one_lt_aleph0.trans (N.prep j).high.aleph0_lt

omit [WellFoundedLT K] in
/-- So the partial ordering with one element satisfies every chain condition which occurs here. -/
theorem unit_chainCondition (N : IndexData K) (j : N.Place) :
    ChainCondition (N.prep j).ξ PUnit.{u+1} := cc_of_size (mk_punit.trans_lt (N.one_lt j))

omit [WellFoundedLT K] in
/-- The prepared cardinals are measurable. -/
theorem HasLargeCardinals.measurable {χ : Cardinal.{u}} (T : N.HasLargeCardinals χ) (j : N.Place) :
    IsMeasurable (N.prep j).ξ := .of_anticipatesBelow (N.prep j).high (T.below j) (T.super j)

/-- P with the preparations up to j is ξ_j-Knaster. For ξ_j is weakly compact, there are at most ξ_j
conditions, and the ξ_j-chain condition is a property of the preparation of ξ_j. -/
theorem isKnasterAt_upto (N : IndexData K) (few : #P < (N.prep ⊥).a)
    (measurable : ∀ j, IsMeasurable (N.prep j).ξ) (j : N.Place) :
    IsKnasterAt (N.prep j).ξ ((N.prep j).name (N.Before P j)).TwoStep := by
  have inf := (N.prep j).high.aleph0_lt
  refine .inr ⟨(measurable j).isWeaklyCompact, (N.prep j).chainCondition (N.card_before_lt few j)
    (measurable j), .small (one_lt_aleph0.trans (inf.trans (lt_succ _))) (lt_succ_of_le ?_)⟩
  change #(N.Before P j × (N.prep j).forcing.Condition) ≤ _
  rw [mk_prod, lift_id, lift_id]
  exact mul_le_of_le inf.le ((N.card_before_lt few j).trans (N.prep j).below).le
    (N.prep j).card_forcing_le

namespace Surroundings
variable (S : N.Surroundings P) (few : #P < (N.prep ⊥).a)

/-! ### Uniform comparison

We consider the iteration of all steps together with one more step, and we compare the conditions of
every step by means of its initial part only.
-/

variable {S few} (L : S.Continuation few)

namespace Continuation

/-- The iteration of all steps, where the conditions are compared uniformly: a step sees only P and
the preparations before its place. -/
def uniform : FullSupportIteration P (WithTop N.Step) (WithLast (S.Values few) L.Z) :=
  L.iteration.uniform L.part L.canCorrectNames

/-- This is what a step sees in the sense of uniform comparison. -/
theorem uniform_see : ∀ k w q, L.uniform.see k w q =
    (S.onLine (few := few) w fun k ↦ q (k : WithTop N.Step)).restrict (N.below (L.place k))
  | ⊤, _, _ => rfl
  | (k : N.Step), w, q => S.part_see few k w fun k ↦ q k

/-- If j lies before the place of a step, then this step has lower bounds, for fewer than ξ_j
requests over P and the preparations before its place, if this is true of the last step. -/
theorem hasBounds {j : N.Place} (h : HasLowerBounds (N.prep j).ξ (L.part ⊤).take L.name) :
    ∀ k, (j : WithTop N.Place) < L.place k →
      HasLowerBounds (N.prep j).ξ (L.part k).take (L.iteration.R k)
  | ⊤, _ => h
  | (k : N.Step), l => S.hasBounds few k (WithTop.coe_lt_coe.mp l)

/-! ### The steps up to a place

The steps whose place is at most j are the preparations up to j and the steps beside them. With
respect to uniform comparison each of the latter is a name over P with the preparations before j,
and so all of them together are described by the full product of these names.
-/

/-- The preparations at the places in I. -/
def lines (_ : S.Continuation few) (I : Set N.Place) : Set (WithTop N.Step) :=
  {k | ∃ i ∈ I, k = (Step.line i : N.Step)}

/-- P with the preparations at the places in I describes these preparations. -/
def lineDescription {I : Set N.Place} (s : IsLowerSet I) :
    L.iteration.Description (L.lines I) (N.LineOn P I) :=
  ((S.lineDescription few s).snoc L.name L.default).congr fun k ↦
    ⟨fun ⟨i, hi, e⟩ ↦ ⟨_, ⟨i, hi, rfl⟩, e.symm⟩, fun ⟨_, ⟨i, hi, e⟩, e'⟩ ↦ ⟨i, hi, by rw [e, e']⟩⟩

variable {L} in
/-- The preparation at i belongs to these steps if and only if i belongs to I. -/
theorem line_mem {i : N.Place} {I : Set N.Place} :
    ((Step.line i : N.Step) : WithTop N.Step) ∈ L.lines I ↔ i ∈ I :=
  ⟨fun ⟨_, h, e⟩ ↦ Step.line.inj (WithTop.coe_injective e) ▸ h, fun h ↦ ⟨i, h, rfl⟩⟩

/-- The preparations up to j are the preparations before j and the one at j. -/
theorem lines_Iic {j : N.Place} {k : WithTop N.Step} :
    k ∈ L.lines (Iic j) ↔ k ∈ L.lines (Iio j) ∨ k = (Step.line j : N.Step) := by
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact (mem_Iic.mp hi).lt_or_eq.imp (fun l ↦ ⟨i, l, rfl⟩) fun e ↦ by rw [e]
  rintro (⟨i, hi, rfl⟩ | rfl)
  exacts [⟨i, mem_Iic.mpr (mem_Iio.mp hi).le, rfl⟩, ⟨j, self_mem_Iic, rfl⟩]

/-- P with the preparations up to j, as a two-step iteration, describes these preparations. -/
def uptoDescription (j : N.Place) :
    L.iteration.Description (L.lines (Iic j)) ((N.prep j).name (N.Before P j)).TwoStep :=
  ((L.lineDescription (.Iio j)).twoStep (.single (R := (N.prep j).name (N.Before P j)) L.nil
    (Step.line j : N.Step) (f := id) Function.surjective_id fun _ _ _ _ ↦ Iff.rfl) (by
      rintro _ rfl h
      exact lt_irrefl j (line_mem.mp h))).congr fun _ ↦ L.lines_Iic

/-- What describes preparations with respect to the actual comparison also describes them with
respect to the uniform one. -/
def ofLines {L : S.Continuation few} {I : Set N.Place} {C : Type u} [Preorder C]
    (d : L.iteration.Description (L.lines I) C) : L.uniform.Description (L.lines I) C :=
  d.uniform (by rintro _ ⟨i, _, rfl⟩ c; exact le_rfl)

/-- The steps up to the place j which are not preparations. They stand beside the preparations. -/
def besides (j : N.Place) : Set (WithTop N.Step) := {k | L.place k ≤ j ∧ k ∉ L.lines univ}

/-- These steps, compared uniformly, as a name over P with the preparations before j. -/
def sideName (j : N.Place) : PosetName (N.Before P j)
    (∀ k : L.besides j, WithLast (S.Values few) L.Z k) :=
  PosetName.all fun k ↦ (L.uniform.R k).pull (N.forget k.property.1)

/-- It describes these steps. -/
def sideDescription (j : N.Place) :
    (ofLines (L.lineDescription (.Iio j))).Further (L.besides j) (L.sideName j) :=
  (Description.Further.all L.nil (fun k : L.besides j ↦ .single L.nil k.val (f := id)
    Function.surjective_id fun w q _ _ ↦ PosetName.le_congr (L.uniform.R k)
      ((UniformIteration.restrict_restrict (N.below_mono k.property.1) _).trans
        (L.uniform_see k w q).symm)) fun h h' ↦ Subtype.ext (h.symm.trans h')).congr fun k ↦
    ⟨fun h ↦ ⟨⟨k, h⟩, rfl⟩, fun ⟨k', h⟩ ↦ (show k = k' from h) ▸ k'.property⟩

/-- The steps up to the place j are the preparations up to j and the steps beside them. -/
theorem place_le_iff {j : N.Place} {k : WithTop N.Step} :
    k ∈ {k | L.place k ≤ j} ↔ k ∈ L.lines (Iic j) ∪ L.besides j := by
  refine ⟨fun h ↦ (em (k ∈ L.lines univ)).imp (fun l ↦ ?_) fun l ↦ ⟨h, l⟩,
    fun h ↦ h.elim ?_ And.left⟩
  · obtain ⟨i, _, rfl⟩ := l
    exact ⟨i, WithTop.coe_le_coe.mp h, rfl⟩
  rintro ⟨i, hi, rfl⟩
  exact WithTop.coe_le_coe.mpr hi

/-- All steps up to the place j, compared uniformly, are described by P with the preparations up to
j and this name. -/
def uniformUpto (j : N.Place) : L.uniform.Description {k | L.place k ≤ j}
    ((L.sideName j).pull (PosetName.fst ((N.prep j).name (N.Before P j)))).TwoStep :=
  ((ofLines (L.uptoDescription j)).twoStep ((L.sideDescription j).pull _ fun _ _ ↦ rfl)
    fun _ h ⟨i, _, e⟩ ↦ h.2 ⟨i, trivial, e⟩).congr fun _ ↦ L.place_le_iff

/-- With respect to the actual comparison, too, the steps up to the place j see nothing outside of
these steps. -/
theorem upto_isClosed (j : N.Place) : ∀ k ∈ {k | L.place k ≤ j}, ∀ {w q q'},
    (∀ i ∈ ∅ ∪ {k | L.place k ≤ j}, q i = q' i) → L.iteration.see k w q = L.iteration.see k w q'
  | ⊤, h, _, _, _, _ => ((WithTop.coe_lt_top j).not_ge h).elim
  | (k : N.Step), h, _, _, _, e =>
    have h : S.place k ≤ j := WithTop.coe_le_coe.mp h
    see_congr (fun i hi ↦ e (Step.line i : N.Step) (.inr (WithTop.coe_le_coe.mpr (hi.le.trans h))))
      fun p hp ↦ e (Step.cohen p : N.Step) (.inr (WithTop.coe_le_coe.mpr
        ((N.seat_lt p).le.trans ((hp ▸ h : S.place (.second p) ≤ j)))))

/-- So they form an iteration over P, and this iteration describes them. -/
def upto (j : N.Place) : L.iteration.Description {k | L.place k ≤ j}
    ((Description.start L.iteration L.nil).over _ (L.upto_isClosed j) L.nil
      fun _ _ h ↦ h).toName.TwoStep :=
  ((Description.start _ L.nil).twoStep (Description.overFurther _ _ _ _ _) fun _ _ h ↦ h).congr
    fun _ ↦ ⟨.inr, fun h ↦ h.elim False.elim id⟩

/-! ### Closure and chain conditions

We show that the steps up to j are ξ_j-Knaster, and that the term forcings of all other steps are
<ξ_j-closed. So the iteration factors at ξ_j. The hypothesis on the last step is that it has lower
bounds for fewer than ξ_j requests, where the requests are made by P and the preparations. The
partial ordering in the surroundings has to be Knaster at the smallest prepared cardinal.
-/

section
variable (measurable : ∀ j, IsMeasurable (N.prep j).ξ)
    (thin : IsKnasterAt (N.prep ⊥).ξ S.beside.TermForcing) {j : N.Place}

include measurable thin in
/-- The steps up to the place j, compared uniformly, are ξ_j-Knaster. -/
theorem uniformUpto_isKnasterAt : IsKnasterAt (N.prep j).ξ
    ((L.sideName j).pull (PosetName.fst ((N.prep j).name (N.Before P j)))).TwoStep := by
  have few' : #(L.besides j) < (N.prep j).ξ := (mk_set_le _).trans_lt
    (card_withTop_step_lt.trans_le ((N.a_mono j).trans (N.prep j).below.le))
  have side : IsKnasterAt (N.prep j).ξ (L.sideName j).TermForcing :=
    PosetName.all_isKnasterAt (N.prep j).high.isRegular few' fun
      | ⟨⊤, h, _⟩ => ((WithTop.coe_lt_top j).not_ge h).elim
      | ⟨(k : N.Step), h, h'⟩ => (S.isKnasterAt few thin k (WithTop.coe_le_coe.mp h) fun ⟨i, _, e⟩ ↦
          h' ⟨i, trivial, e ▸ rfl⟩).pull (fun x ↦ ⟨x.val⟩) fun _ _ ⟨z, a, b⟩ ↦
            ⟨⟨z.val⟩, fun _ ↦ a _, fun _ ↦ b _⟩
  have rf : (L.sideName j).CanCorrectNames := fun p x y h ↦ by
    choose w a b using fun k : L.besides j ↦ (((L.canCorrectNames k.val).initial (L.part k)).pull
      (N.forget k.property.1)) p (x k) (y k) (h k)
    exact ⟨w, a, fun c k ↦ b k c⟩
  exact .map (coveredByTerms (L.sideName j) rf _).dense
    (side.prod (N.isKnasterAt_upto few measurable j) (N.prep j).high.aleph0_lt.le)

include measurable thin in
/-- The same is true for the actual comparison. -/
theorem isKnasterAt_of_description {C : Type u} [Preorder C]
    (d : L.iteration.Description {k | L.place k ≤ j} C) : IsKnasterAt (N.prep j).ξ C := by
  let u := L.uniformUpto j
  have le {w q w' q'} (h : u.of w q ≤ u.of w' q') : d.of w q ≤ d.of w' q' :=
    d.le_iff.mpr ((u.le_iff.mp h).imp_right fun h k hk ↦ (L.iteration.R k).mono
      ((L.part k).above _) (h k hk))
  refine (L.uniformUpto_isKnasterAt measurable thin).pull
    (fun c ↦ u.of (d.base c) (d.extend c L.nil)) fun a b ⟨z, hz, hz'⟩ ↦ ?_
  obtain ⟨w, q, rfl⟩ := u.onto z
  exact ⟨d.of w q, (le hz).trans_eq (d.of_extend a _), (le hz').trans_eq (d.of_extend b _)⟩

end

section
variable {j : N.Place} (h : HasLowerBounds (N.prep j).ξ (L.part ⊤).take L.name)
include h

/-- The term forcing for a step after the place j is <ξ_j-closed, if we compare uniformly. -/
theorem uniformTerm_isLtClosed {k : WithTop N.Step} (hk : (j : WithTop N.Place) < L.place k) :
    IsLtClosed.{u, u} (N.prep j).ξ (L.uniform.R k).TermForcing :=
  closed_of_directed
    ((L.hasBounds h k hk).initial (L.part k) (ζ := .refl _)).termForcing_directedClosed

/-- The same is true for the actual comparison. -/
theorem term_isLtClosed {k : WithTop N.Step} (hk : (j : WithTop N.Place) < L.place k) :
    IsLtClosed.{u, u} (N.prep j).ξ (L.iteration.R k).TermForcing :=
  have := (L.part k).orderTop
  closed_of_directed (L.hasBounds h k hk).termForcing_directedClosed

variable (measurable : ∀ j, IsMeasurable (N.prep j).ξ)
    (thin : IsKnasterAt (N.prep ⊥).ξ S.beside.TermForcing)

variable (j) in
/-- The iteration with uniform comparison is covered by its steps up to j and by the term forcings
of all other steps. -/
def uniformCover := (L.uniformUpto j).cover fun k _ ↦ (L.canCorrectNames k).initial (L.part k)

include measurable thin

/-- The iteration with uniform comparison factors at every prepared cardinal ξ_j, beside every
partial ordering with the ξ_j-chain condition. -/
theorem uniform_factorsBeside {Z : Type u} [Preorder Z] (cc : ChainCondition (N.prep j).ξ Z) :
    FactorsUpToProjection (N.prep j).ξ L.uniform.toName.TwoStep Z :=
  ⟨(N.prep j).high.isRegular, fun c ↦ ⟨_, _, inferInstance, inferInstance,
    closed_pi fun k ↦ L.uniformTerm_isLtClosed h (not_le.mp k.property),
    (measurable j).isWeaklyCompact.prod
      ((L.uniformUpto_isKnasterAt measurable thin).cc (N.prep j).high) cc,
    (L.uniformCover j).onto, (L.uniformCover j).dense c⟩⟩

/-- Therefore the iteration factors, too. -/
theorem factorsBeside {Z : Type u} [Preorder Z] (cc : ChainCondition (N.prep j).ξ Z) :
    FactorsUpToProjection (N.prep j).ξ L.iteration.toName.TwoStep Z :=
  (L.uniform_factorsBeside h measurable thin cc).down
    (L.iteration.fromUniform L.part L.canCorrectNames) (fromUniform_onto _ _)

/-- So ξ_j remains regular. -/
theorem isRegular {B : Type u} [CompleteBooleanAlgebra B]
    (m : CompletionMap L.iteration.toName.TwoStep B) :
    PreservesRegular B (N.prep j).ξ :=
  (L.factorsBeside h measurable thin (N.unit_chainCondition j)).isRegular m

end

end Continuation

end Surroundings

/-! ### The forcing at one index and its surroundings as names over P

If there is no last step, and if the additional Cohen part has no coordinates, then the iteration of
all steps is nothing but P, followed by the product of the forcing at the index with the additional
partial ordering. We write down this description, in the sense of
GlobalIteration/RearrangingTheSteps.
-/

/-- P and P with all preparations before θ are the same, since there are no such preparations. -/
def startIso (N : IndexData K) (P : Type u) [Preorder P] [OrderTop P] : P ≃o N.Before P ⊥ where
  toFun w := (w, N.line.nil _)
  invFun e := e.1
  left_inv _ := rfl
  right_inv _ := UniformIteration.On.ext rfl fun _ h ↦ (not_lt_bot (mem_Iio.mp h)).elim
  map_rel_iff' := UniformIteration.le_iff.trans
    (and_iff_left fun _ h ↦ (not_lt_bot (mem_Iio.mp h)).elim)

/-- So P with the preparations before θ tells us nothing but the element of P. -/
theorem startIso_eq {S : N.Surroundings P} {few : #P < (N.prep ⊥).a} (w : P)
    (q : ∀ k, S.Values few k) : N.startIso P w = S.before ⊥ w q :=
  UniformIteration.On.ext rfl fun _ h ↦ (not_lt_bot (mem_Iio.mp h)).elim

/-- From P with the forcing at one index we may forget everything but P and the preparations at the
places in the initial segment I. -/
def nameToLine (N : IndexData K) (P : Type u) [Preorder P] [OrderTop P] (few : #P < (N.prep ⊥).a)
    {I : Set N.Place} (s : IsLowerSet I) : Projection (N.name P few).TwoStep (N.LineOn P I) :=
  (projectionOfIso (N.nameIso P few)).comp
    (((Surroundings.none N P).alone few).lineDescription s).restrict

namespace Surroundings
variable (S : N.Surroundings P) (few : #P < (N.prep ⊥).a)

/-- The steps which belong to the forcing at the index itself. -/
def own (N : IndexData K) : Set N.Step := {k | k ≠ .beside ∧ k ≠ .cohen ⊤}

/-- The name for the forcing at the index describes these steps. -/
def ownDescription :
    (Description.start (S.iteration few) (S.nil few)).Further (own N) (N.name P few) :=
  Description.Further.recode (R := ((none N P).alone few).iteration.toName) {
    of q
      | (.line i : N.Step) => q (.line i)
      | ⊤ | (.beside : N.Step) => ⟨⟩
      | (.cohen ⊤ : N.Step) => (none N P).nil few (.cohen ⊤)
      | (.cohen (p : N.Height) : N.Step) => q (.cohen p)
      | (.second p : N.Step) => q (.second p)
    loc e := funext fun
      | ⊤ | (.beside : N.Step) | (.cohen ⊤ : N.Step) => rfl
      | (.line _ : N.Step) | (.cohen (_ : N.Height) : N.Step) | (.second _ : N.Step) =>
        e _ ⟨by simp, by simp⟩
    le_iff := ⟨fun h k hk ↦ match k with
        | .line i => h (Step.line i : N.Step)
        | .beside => (hk.1 rfl).elim
        | .cohen ⊤ => (hk.2 rfl).elim
        | .cohen (p : N.Height) => h (Step.cohen p : N.Step)
        | .second p => h (Step.second p : N.Step), fun h ↦ fun
        | ⊤ | (.beside : N.Step) => le_rfl
        | (.cohen ⊤ : N.Step) => PosetName.refl _ _ _
        | (.line i : N.Step) => h (.line i) ⟨by simp, by simp⟩
        | (.cohen (p : N.Height) : N.Step) => h (.cohen p) ⟨by simp, by simp⟩
        | (.second p : N.Step) => h (.second p) ⟨by simp, by simp⟩⟩
    onto c := ⟨fun
      | .line i => c (Step.line i : N.Step)
      | .beside => S.largest
      | .cohen ⊤ => S.nil few (.cohen ⊤)
      | .cohen (p : N.Height) => c (Step.cohen p : N.Step)
      | .second p => c (Step.second p : N.Step), funext fun
      | ⊤ | (.line _ : N.Step) | (.beside : N.Step) | (.cohen (_ : N.Height) : N.Step)
      | (.second _ : N.Step) => rfl
      | (.cohen ⊤ : N.Step) => (eq_one_iff_unique.mp (card_cohen_zero ⊥)).1.elim _ _⟩
  } (N.decode P few) fun _ _ _ ↦ Iff.rfl

/-- A condition of the iteration of all steps and the condition of the forcing at the index which it
gives us have the same values at the preparations. -/
theorem nameToLine_own {I : Set N.Place} (s : IsLowerSet I) (w : P) (q : ∀ k, S.Values few k) :
    N.nameToLine P few s (w, (S.ownDescription few).of q) = (S.onLine w q).restrict I :=
  congrArg ((((none N P).alone few).lineDescription s).of w) ((N.decode P few).apply_symm_apply _)

/-- If no subsets are added by the additional Cohen part, then all its conditions are equivalent. -/
theorem cohen_trivial (h : S.κ = 0) (e x y) : (S.rel few (.cohen ⊤)).le e x y :=
  fun i ↦ (mk_eq_zero_iff.mp ((mk_ord_toType S.κ).trans h)).elim i

/-- Surroundings which consist of one partial ordering, without additional Cohen subsets. -/
def withForcing {Y : Type u} (R : PosetName (N.Before P ⊥) Y) (y₀ : Y) (top : ∀ w x, R.le w x y₀)
    (refines : R.CanCorrectNames) : N.Surroundings P where
  B := Y
  beside := R
  largest := y₀
  le_largest := top
  refines := refines
  seat := ⊥
  κ := 0
  many := .inl rfl

/-- If no additional Cohen subsets are added, then the iteration of all steps is described by P with
the product of the forcing at the index and the partial ordering which stands beside it. -/
def aloneDescription (h : S.κ = 0) : (S.alone few).iteration.Description univ
    ((N.name P few).prodName (S.beside.pull (projectionOfIso (N.startIso P)))).TwoStep :=
  ((((Description.start _ (S.nil few)).twoStep ((S.ownDescription few).prod (.single (S.nil few)
    .beside (f := id) Function.surjective_id fun _ _ _ _ ↦ PosetName.le_congr S.beside
      (startIso_eq _ _)) fun _ e h ↦ h.1 e) fun _ _ h ↦ h).snoc (S.alone few).name ⟨⟩).grow fun
        | ⊤, _ => fun _ _ _ ↦ le_rfl
        | (.beside : N.Step), h => (h ⟨_, .inr (.inr rfl), rfl⟩).elim
        | (.cohen ⊤ : N.Step), _ => S.cohen_trivial few h
        | (.line i : N.Step), h => (h ⟨_, .inr (.inl ⟨by simp, by simp⟩), rfl⟩).elim
        | (.cohen (p : N.Height) : N.Step), h => (h ⟨_, .inr (.inl ⟨by simp, by simp⟩), rfl⟩).elim
        | (.second p : N.Step), h => (h ⟨_, .inr (.inl ⟨by simp, by simp⟩), rfl⟩).elim)

end Surroundings

/-- The term forcing for the partial ordering with one element is Knaster. -/
theorem onePoint_isKnasterAt (N : IndexData K) (P : Type u) [Preorder P] [OrderTop P] :
    IsKnasterAt (N.prep ⊥).ξ (Surroundings.none N P).beside.TermForcing :=
  .small (N.one_lt ⊥) ((mk_le_of_injective (f := fun x ↦ x.val) fun ⟨_⟩ ⟨_⟩ e ↦
    congrArg _ e).trans_lt (mk_punit.{u}.trans_lt (N.one_lt ⊥)))

end PartialMemory.IndexData

end TreeProperty
