module

public import NoAronszajn.BooleanExtensions.CoherentChoices
public import NoAronszajn.Forcing.ClosedRest
public import NoAronszajn.GlobalIteration.FactoringAtAPlace
public import NoAronszajn.PreparedCardinals.PrinciplesAtAPreparedCardinal

/-!
# The forcing as it is seen from one place

Let ξ_j be one of the prepared cardinals of an index. When is (τ,ξ_j) a good pair in the extension
by the forcing at this index? For a single prepared cardinal this question has been answered in
PreparedCardinals/PrinciplesAtAPreparedCardinal: there we have a theorem about an iteration of a few
partial orderings, each of which plays its own role. In this chapter we sort the steps of the
forcing at the index in such a way that they play these roles for the cardinal ξ_j. We admit that
another partial ordering and one more Cohen part stand beside the forcing, and that a further step
comes after it, because the theorem is needed for an old index in the presence of a bridge, too.

**The idea.** We stand at the place j and look around. The steps of the iteration fall into the
following groups.

* *The base* consists of P and the preparations at all places before j. It is small.
* Then there is *the preparation* of ξ_j itself.
* *The forcing* M(β,τ,ξ_j) is defined over the base. If j is the place of a height, then it is the
  Mitchell-type forcing for this height. If j is the smallest place, so that ξ_j = θ, then it has to
  stand beside the forcing at the index, as a bridge does.
* *What stands beside* are the other steps up to the place j which are not preparations: the
  Mitchell-type forcings for the smaller heights, the other Cohen parts whose width belongs to a
  place before j, and the partial ordering beside the forcing at the index. They are defined over
  the base, too.
* *The Cohen parts of width a_j.* One of them belongs to the forcing for the next height. If j is
  the smallest place, then there are more of them, one for every height without an immediate
  predecessor. Their values are names over the base.
* *The next steps* are all steps whose place is the next place p: the preparation there, the second
  coordinate of the forcing for the height p, and the Cohen parts whose width belongs to p.
* *The later steps* have places after p.

The next steps are the critical ones. The second coordinate for the height p is defined over its
Cohen part, and this is one of the Cohen parts of width a_j. So the next steps are not defined over
the base and the preparation of ξ_j. They are one name over the base, the preparation and the Cohen
parts of width a_j together, and all we can say is that this name is closed in the sense of uniform
comparison. More precisely, it has lower bounds for fewer than ξ_j requests which are made by the
base and the preparation of ξ_j (`nextPart_hasBounds`). This is what the theorem on one prepared
cardinal asks for.

The later steps do no harm. The steps up to p have the ξ_p-c.c., and the later ones are <ξ_p-closed
if their conditions are compared uniformly. So by Easton's lemma they add no new sequences of length
less than ξ_p. Here it is important that we divide the steps at p and not at j: a cofinal branch
through a tree of height ξ_j is a sequence of length ξ_j, and ξ_j < ξ_p.

In the last section j is the place of a height p. Then we can say explicitly what stands beside the
preparation of ξ_p and the forcing for this height.

All this is formulated with the descriptions of GlobalIteration/RearrangingTheSteps.

## Main definitions

* `PartialMemory.IndexData.Surroundings.cohenAt`: the Cohen parts whose width belongs to a place.
* `PartialMemory.IndexData.Surroundings.Continuation.side`: the steps which stand beside a place.
* `PartialMemory.IndexData.Surroundings.Continuation.nextPart`: the next steps, as one name.
* `PartialMemory.IndexData.Surroundings.besideHeight`: what stands beside the preparation of a
  height and beside the forcing for this height.

## Main results

* `PartialMemory.IndexData.Surroundings.Continuation.nextPart_hasBounds`: lower bounds for the next
  steps.
* `PartialMemory.IndexData.Surroundings.Continuation.aroundDescription`: the steps up to the next
  place are described by these parts.
* `PartialMemory.IndexData.Surroundings.Continuation.isGoodPair_of_side`: (τ,ξ_j) is a good pair, if
  the steps beside the place j have the right form.
* `PartialMemory.IndexData.Surroundings.Continuation.besideDescription`: the steps which stand
  beside a height.
-/

@[expose] public section

open Cardinal Set Order TauCeti.Forcing
open scoped Classical
universe u
noncomputable section

namespace TreeProperty.PartialMemory.IndexData
open Posets Iterations CohenByNames FullSupportIteration
open PreparedCardinal PartialFunctions
variable {K : Type u} [LinearOrder K] [WellFoundedLT K] {N : IndexData K} {P : Type u} [Preorder P]
    [OrderTop P]

namespace Surroundings
variable (S : N.Surroundings P) (j : N.Place)

/-! ### The parts of the forcing around ξ_j

There are fewer than a_j Cohen parts of width a_j. Their product is presented by a partial ordering
of the ground model, namely by the product of the partial orderings of the Cohen conditions, whose
values are arbitrary names. Together with P and the preparations up to j the Cohen parts of width
a_j form the partial ordering over which the next steps are defined.
-/

/-- The Cohen parts whose width belongs to the place j. -/
abbrev CohenAt : Type u := {c : WithTop N.Height // S.seatOf c = j}

/-- The product of these Cohen parts, as a name over P and all preparations before j. -/
def cohenAt : PosetName (N.Before P j) (∀ c : S.CohenAt j, N.Cohen P j (N.size S.κ c)) :=
  PosetName.all fun c ↦ cohenPoset (N.width j) (Projection.refl _) (Idx (N.size S.κ c))

/-- It is presented by the product of the partial orderings of the Cohen conditions, in which a
larger function is an extension. -/
def cohenPresentationAt : GroundPresentation (S.cohenAt j)
    (∀ c : S.CohenAt j, Fn (N.width j) (Idx (N.size S.κ c)) (BitName (N.Before P j))) :=
  .all fun _ ↦ cohenPresentation (N.width_reg j).aleph0_le _ _

end Surroundings

namespace Surroundings.Continuation
variable {S : N.Surroundings P} {few : #P < (N.prep ⊥).a} (L : S.Continuation few) (j : N.Place)

/-- The steps which are these Cohen parts. -/
def cohens (_ : S.Continuation few) (j : N.Place) : Set (WithTop N.Step) :=
  {k | ∃ c : S.CohenAt j, k = (Step.cohen c.val : N.Step)}

/-- What stands beside the place j: the other steps up to j which are not preparations. -/
def side : Set (WithTop N.Step) := {k | L.place k ≤ j ∧ k ∉ L.lines univ ∧ k ∉ L.cohens j}

/-- P with the preparations up to j, and with the Cohen parts whose width belongs to j, describes
these steps. -/
def baseDescription : L.iteration.Description (L.lines (Iic j) ∪ L.cohens j)
    (((N.prep j).name (N.Before P j)).prodName (S.cohenAt j)).TwoStep :=
  -- We replace the place to which the width of a Cohen part belongs by j, which is equal to it.
  have same (c) : ∀ i, S.seatOf c = i → ∃ f : S.Values few (.cohen c) → N.Cohen P i (N.size S.κ c),
      Function.Surjective f ∧ ∀ w q x y, (cohenPoset (N.width i) (Projection.refl (N.Before P i))
        (Idx (N.size S.κ c))).le (S.before (few := few) i w q) (f x) (f y) ↔
          (S.rel few (.cohen c)).le (S.see few (.cohen c) w q) x y := by
    rintro _ rfl
    exact ⟨id, Function.surjective_id, fun _ _ _ _ ↦ Iff.rfl⟩
  ((L.lineDescription (.Iio j)).twoStep ((Description.Further.single
    (R := (N.prep j).name (N.Before P j)) L.nil (Step.line j : N.Step) (f := id)
      Function.surjective_id fun _ _ _ _ ↦ Iff.rfl).prod (.all L.nil (fun c : S.CohenAt j ↦
        .single L.nil (Step.cohen c.val : N.Step) (same c j c.property).choose_spec.1
          fun w q ↦ (same c j c.property).choose_spec.2 w fun k ↦ q k)
          fun h h' ↦ Subtype.ext (Step.cohen.inj (WithTop.coe_injective (h.symm.trans h'))))
            (by rintro _ ⟨c, rfl⟩ h; simp at h)) (by
              rintro _ (rfl | ⟨c, rfl⟩) ⟨i, h, e⟩
              · exact lt_irrefl j (Continuation.line_mem (L := L).mp ⟨i, h, e⟩)
              simp at e)).congr fun _ ↦ (or_congr_left L.lines_Iic).trans or_assoc

/-! ### The next steps

Let p be the place after j. By the rules for the forcing at an index, the steps whose place is p see
only the preparations up to j and the Cohen parts of width a_j. So they form an iteration of their
own over the partial ordering of the last section, and we regard this iteration as a single name.
-/

variable {j} {p : N.Height} (next : j ⋖ (p : N.Place))
include next

/-- What the steps at the next place see depends only on the preparations up to j, on the Cohen
parts whose width belongs to j, and on these steps themselves. -/
theorem next_isClosed : ∀ k ∈ {k | L.place k = (p : N.Place)}, ∀ {w q q'},
    (∀ i ∈ (L.lines (Iic j) ∪ L.cohens j) ∪ {k | L.place k = (p : N.Place)}, q i = q' i) →
      L.iteration.see k w q = L.iteration.see k w q'
  | ⊤, h, _, _, _, _ => (WithTop.top_ne_coe h).elim
  | (k : N.Step), h, _, _, _, e => by
    have h : S.place k = p := WithTop.coe_injective h
    refine see_congr (fun i hi ↦
      e (Step.line i : N.Step) (.inl (.inl ⟨i, next.le_of_lt (h ▸ hi), rfl⟩))) fun r hr ↦
        e (Step.cohen r : N.Step) (.inl (.inr ⟨⟨r, ?_⟩, rfl⟩))
    subst hr
    exact WithBot.coe_injective h ▸ seat_of_covBy next

/-- These steps are different from the steps at the next place. -/
theorem next_disjoint :
    ∀ k ∈ {k | L.place k = (p : N.Place)}, k ∉ L.lines (Iic j) ∪ L.cohens j := by
  rintro k h (⟨i, hi, rfl⟩ | ⟨c, rfl⟩)
  · exact next.lt.not_ge ((WithTop.coe_injective h) ▸ hi)
  exact next.lt.ne (c.property.symm.trans (WithTop.coe_injective h))

/-- The steps at the next place, as a name over P, the preparations up to j, and the Cohen parts
whose width belongs to j. -/
def nextPart : PosetName (((N.prep j).name (N.Before P j)).prodName (S.cohenAt j)).TwoStep
    (∀ k : {k | L.place k = (p : N.Place)}, WithLast (S.Values few) L.Z k) :=
  ((L.baseDescription j).over _ (L.next_isClosed next) L.nil (L.next_disjoint next)).toName

/-- This name has lower bounds for fewer than ξ_j requests which are made by P and the preparations
up to j. -/
theorem nextPart_hasBounds (h : HasLowerBounds (N.prep j).ξ (L.part ⊤).take L.name) :
    HasLowerBounds (N.prep j).ξ (PosetName.forget _ _) (L.nextPart next) := by
  refine FullSupportIteration.hasLowerBounds
    (π' := fun k ↦ (L.part k).take.comp ((N.forget (P := P) k.property.ge).comp
      (projectionOfIso (nextIso next)))) (fun k c x ↦ ?_) (fun k ↦ L.nil k) fun k ↦
        (L.hasBounds h k ((WithTop.coe_lt_coe.mpr next.lt).trans_eq k.property.symm)).over _
  let d := L.baseDescription j
  let y := d.extend c (Description.spread L.nil x)
  exact (congrArg (nextIso next) ((congrArg (N.forget k.property.ge) (L.uniform_see k (d.base c)
    y)).trans (UniformIteration.restrict_restrict (N.below_mono k.property.ge) _))).trans
      ((nextIso_before (S := S) next (w := d.base c) (q := fun k ↦ y k)).trans
        (congrArg (PosetName.forget _ _) (d.of_extend c _)))

/-! ### The theorem about one place

Now we put the parts together. The steps up to the next place p are the preparations up to j, the
Cohen parts of width a_j, the next steps, and what stands beside the place j. We assume that the
latter is described by a forcing M(β,τ,ξ_j) and by another name U over the base. Then the theorem on
one prepared cardinal applies. That ξ_j becomes the successor of τ is easy: the forcing M(β,τ,ξ_j)
collapses the cardinals between τ and ξ_j, and ξ_j is preserved because the iteration factors at
ξ_j.
-/

omit next in
/-- A step up to the next place p is a preparation up to j, or a Cohen part whose width belongs to
j, or a step at p, or it stands beside the place j. -/
theorem place_le_next_iff (next : j ⋖ (p : N.Place)) (k : WithTop N.Step) :
    k ∈ {k | L.place k ≤ (p : N.Place)} ↔
      k ∈ (L.lines (Iic j) ∪ L.cohens j) ∪ ({k | L.place k = (p : N.Place)} ∪ L.side j) := by
  have le : L.place k ≤ (p : N.Place) ↔ L.place k ≤ j ∨ L.place k = (p : N.Place) := by
    match k with
    | ⊤ => exact ⟨fun h ↦ ((WithTop.coe_lt_top _).not_ge h).elim, fun h ↦ h.elim (fun h ↦
        ((WithTop.coe_lt_top _).not_ge h).elim) fun h ↦ (WithTop.top_ne_coe h).elim⟩
    | (k : N.Step) =>
      exact WithTop.coe_le_coe.trans ((le_iff_lt_or_eq.trans (or_congr_left
        next.lt_iff_le_left)).trans (or_congr WithTop.coe_le_coe.symm WithTop.coe_inj.symm))
  have cohens : k ∈ L.cohens j → k ∈ L.besides j := by
    rintro ⟨c, rfl⟩
    exact ⟨WithTop.coe_le_coe.mpr c.property.le, by rintro ⟨i, _, e⟩; simp at e⟩
  refine le.trans ((or_congr_left L.place_le_iff).trans ⟨?_, ?_⟩)
  · rintro ((h | h) | h)
    · exact .inl (.inl h)
    · exact (em (k ∈ L.cohens j)).elim (fun c ↦ .inl (.inr c)) fun c ↦ .inr (.inr ⟨h.1, h.2, c⟩)
    exact .inr (.inl h)
  rintro ((h | h) | (h | h))
  exacts [.inl (.inl h), .inl (.inr (cohens h)), .inr h, .inl (.inr ⟨h.1, h.2.1⟩)]

variable {Y : Type u} {R : PosetName (N.Before P j) Y}
    (side : (L.lineDescription (.Iio j)).Further (L.side j) R)

/-- Let p be the place after j. The steps up to p are described by the parts which we have defined,
together with a name R which describes the steps beside j. -/
def aroundDescription : L.iteration.Description {k | L.place k ≤ (p : N.Place)}
    ((L.nextPart next).prodName (R.pull (PosetName.fst (((N.prep j).name (N.Before P j)).prodName
      (S.cohenAt j))))).TwoStep :=
  ((L.baseDescription j).twoStep (((L.baseDescription j).overFurther _ (L.next_isClosed next) L.nil
    (L.next_disjoint next)).prod (side.pull (PosetName.fst _) fun _ _ ↦ rfl) fun k h e ↦
      next.lt.not_ge (WithTop.coe_le_coe.mp ((show L.place k = _ from e) ▸ h.1))) fun k h h' ↦
        h.elim (L.next_disjoint next k · h') fun h ↦ h'.elim (fun ⟨i, _, e⟩ ↦ h.2.1 ⟨i, trivial, e⟩)
          h.2.2).congr (L.place_le_next_iff next)

section
variable {χ : Cardinal.{u}} (T : N.HasLargeCardinals χ) {B : Type u} [CompleteBooleanAlgebra B]
include T

/-- Let p be the place after j. Suppose that the steps beside j are described by a forcing
M(β,τ,ξ_j) with τ ≤ b_j and by another name U. We assume that the base has fewer than b_j elements
and satisfies `BaseAt` at all levels, and that U is presented by a companion. We also need that the
partial ordering beside the forcing at the index is θ-Knaster if its conditions are compared
uniformly, and that the last step has lower bounds for fewer than ξ_p requests. Then (τ,ξ_j) is a
good pair in the extension by all steps. -/
theorem isGoodPair_of_side (thin : IsKnasterAt (N.prep ⊥).ξ S.beside.TermForcing)
    (hB : #S.B < χ) (hκ : S.κ < χ) {V Y Λ : Type u} [Preorder V] [Preorder Λ]
    {π : Projection (N.Before P j) V} {β τ : Cardinal.{u}}
    (r : MitchellParameters π β τ (N.prep j).ξ) {U : PosetName (N.Before P j) Y}
    (side : (L.lineDescription (.Iio j)).Further (L.side j) (r.forcing.prodName U))
    (bd : HasLowerBounds (N.prep p).ξ (L.part ⊤).take L.name)
    (few_b : #(N.Before P j) < (N.prep j).b) (low : τ ≤ (N.prep j).b)
    {𝔟 : Levels τ} (base : ∀ b ∈ 𝔟.set, BaseAt (N.Before P j) V β b)
    (l : GroundPresentation U Λ) (E : (N.prep j).Companion 𝔟 Λ)
    (m : CompletionMap L.iteration.toName.TwoStep B) :
    Centering.IsGoodPair B τ (N.prep j).ξ := by
  have lt : (N.prep j).ξ < (N.prep p).ξ := N.ξ_strictMono next.lt
  have bd' := bd.mono lt.le
  let around := L.aroundDescription next side
  have small : #(∀ k : {k | L.place k = (p : N.Place)}, WithLast (S.Values few) L.Z k) < χ :=
    mk_pi_lt T.high ((mk_set_le _).trans_lt (card_withTop_step_lt.trans ((N.prep ⊥).below.trans
      (T.below ⊥)))) fun
      | ⟨⊤, h⟩ => (WithTop.top_ne_coe h).elim
      | ⟨(k : N.Step), _⟩ => S.card_values_lt few T.high T.below hB hκ k
  -- Both principles hold in the extension by the steps up to p.
  have both := (N.prep j).principles_of_presentation few_b T.high.isStrongLimit (T.below _)
    (T.super _) r low base l E (S.cohenPresentationAt j) ((N.prep j).closedCompanion_cohen
      ((mk_le_of_injective (f := fun c : S.CohenAt j ↦ (Step.cohen c.val : N.Step)) fun _ _ e ↦
        Subtype.ext (Step.cohen.inj e)).trans_lt (card_step_lt.trans_le (N.a_mono j)))
          (N.width_reg j) le_rfl (N.width_lt j) ((letters (N.prep j).base.isStrongLimit
            (few_b.trans (N.prep j).lt)).trans (N.prep j).below) _)
    (fun _ ↦ SmallSupport.empty _ (N.width_reg j).pos _)
    (fun _ _ _ ↦ PosetName.supportProd_le_empty _ (N.width_reg j).pos _ _) (L.nextPart next)
    (L.nextPart_hasBounds next bd') (fun k ↦ L.nil k) small
  -- The iteration projects to the forcing M(β,τ,ξ_j), and this forcing collapses.
  let ρ : Projection ((L.nextPart next).prodName ((r.forcing.prodName U).pull
      (PosetName.fst _))).TwoStep r.forcing.TwoStep := {
    toFun x := (x.1.1, x.2.2.1)
    mono _ _ l := ⟨l.1.1, l.2.2.1⟩
    lift := by
      rintro ⟨⟨w, a⟩, x, y, z⟩ ⟨w', y'⟩ ⟨l, h⟩
      exact ⟨((w', a), (x, (y', z))), ⟨⟨l, PosetName.refl _ _ _⟩, PosetName.refl _ _ _,
        h, PosetName.refl _ _ _⟩, le_rfl⟩ }
  -- All other steps are closed, and so they add no new sequences of length less than ξ_p.
  have same := (around.cover fun k _ ↦ L.canCorrectNames k).addsNoSequences
    (closed_pi fun k ↦ L.term_isLtClosed bd (not_le.mp k.property)) (.of_cc
      (N.prep p).high.isRegular ((L.isKnasterAt_of_description T.measurable thin around).cc
        (N.prep p).high))
  have inf := (N.prep p).high.aleph0_lt.le
  have low := r.below.trans lt
  exact {
    lt := r.below
    regular := (N.prep _).high.isRegular
    safe := L.isRegular bd' T.measurable thin m
    collapse _ k := ((r.collapses.pull ρ).pull around.restrict).ontoVal_eq_top m k
    principles := ⟨_, _, m, treePropertyForSystems_of_addsNoSequences same inf low lt both.1,
      coherentChoicesAt_of_addsNoSequences same inf low lt both.2⟩ }

end

end Surroundings.Continuation

/-! ### What stands beside a height

Let p be a height. The steps up to the place p which are not preparations, and which are not Cohen
parts of width a_p, are the two steps of the forcing for the height p, the partial ordering beside
the forcing at the index, the two steps of the forcing for every smaller height, and the other Cohen
parts whose width belongs to a place before p. All of them are defined over P and the preparations
before p, or over a part of it. So we obtain one name for the forcing for the height p, and another
one for everything else.
-/

namespace Surroundings
variable (S : N.Surroundings P) (few : #P < (N.prep ⊥).a) (p : N.Height)

/-- The Cohen parts whose width belongs to a place before p, and which do not belong to the forcing
for a height up to p. -/
abbrev OtherCohenParts : Type u := {c : WithTop N.Height // ¬c ≤ p ∧ S.seatOf c < p}

/-- What stands beside the preparation of the height ξ_p and beside the forcing for this height: the
partial ordering beside the forcing at the index, the forcings for all smaller heights, and the
other Cohen parts whose width belongs to an earlier place. -/
def besideHeight : PosetName (N.Before P p) (S.B ×
    ((∀ r : Iio p, (N.parameters P few r).Condition) ×
      ∀ c : S.OtherCohenParts p, N.Cohen P (S.seatOf c) (N.size S.κ c))) :=
  (S.beside.pull (N.between bot_le)).prodName
    ((PosetName.all fun r : Iio p ↦ (N.parameters P few r).forcing.pull
      (N.between (WithBot.coe_lt_coe.mpr r.property).le)).prodName
    (PosetName.all fun c : S.OtherCohenParts p ↦ (cohenPoset (N.width (S.seatOf c))
      (Projection.refl _) (Idx (N.size S.κ c))).pull (N.between c.property.2.le)))

end Surroundings

namespace Surroundings.Continuation
variable {S : N.Surroundings P} {few : #P < (N.prep ⊥).a} (L : S.Continuation few)

/-- The two steps of the forcing for the height p. -/
def heightSteps (_ : S.Continuation few) (p : N.Height) : Set (WithTop N.Step) :=
  {k | k = (Step.cohen p : N.Step) ∨ k = (Step.second p : N.Step)}

/-- The forcing for the height p describes its two steps. -/
def heightDescription {j : N.Place} (p : N.Height)
    {R : PosetName (N.Before P j) (N.parameters P few p).Condition}
    (h : ∀ {w} {q : ∀ k, S.Values few k} {x y}, R.le (S.before j w q) x y ↔
      (N.parameters P few p).forcing.le (S.before p w q) x y) :
    (L.lineDescription (.Iio j)).Further (L.heightSteps p) R where
  of q := (q (Step.cohen p : N.Step), q (Step.second p : N.Step))
  loc e := Prod.ext (e _ (.inl rfl)) (e _ (.inr rfl))
  le_iff := h.trans ((and_congr_left' (cohen_le_iff (S := S) (few := few))).trans
    ⟨fun ⟨a, b⟩ ↦ by rintro _ (rfl | rfl); exacts [a, b], fun h ↦ ⟨h _ (.inl rfl), h _ (.inr rfl)⟩⟩)
  onto := by
    rintro ⟨x, y⟩
    let q := Function.update (Function.update L.nil (Step.cohen p : N.Step) x)
      (Step.second p : N.Step) y
    have e : q (Step.cohen p : N.Step) = x :=
      (Function.update_of_ne (by simp) _ _).trans (Function.update_self _ _ _)
    exact ⟨q, Prod.ext e (Function.update_self ((Step.second p : N.Step) : WithTop N.Step) _ _)⟩

/-- Which steps stand beside the place of a height p? -/
theorem side_iff (p : N.Height) (k : WithTop N.Step) : k ∈ L.side p ↔ k ∈ L.heightSteps p ∪
    ({k | k = (Step.beside : N.Step)} ∪ ({k | ∃ r : Iio p, k ∈ L.heightSteps r} ∪
      {k | ∃ c : S.OtherCohenParts p, k = (Step.cohen c.val : N.Step)})) := by
  constructor
  · rintro ⟨h, h₁, h₂⟩
    match k with
    | ⊤ => exact ((WithTop.coe_lt_top _).not_ge h).elim
    | (.line i : N.Step) => exact (h₁ ⟨i, trivial, rfl⟩).elim
    | (.beside : N.Step) => exact .inr (.inl rfl)
    | (.second r : N.Step) =>
      rcases (WithBot.coe_le_coe.mp (WithTop.coe_le_coe.mp h)).eq_or_lt with rfl | l
      exacts [.inl (.inr rfl), .inr (.inr (.inl ⟨⟨r, l⟩, .inr rfl⟩))]
    | (.cohen c : N.Step) =>
      by_cases l : c ≤ p
      · obtain ⟨r, rfl⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top WithTop.coe_ne_top l)
        rcases (WithTop.coe_le_coe.mp l).eq_or_lt with rfl | l
        exacts [.inl (.inl rfl), .inr (.inr (.inl ⟨⟨r, l⟩, .inl rfl⟩))]
      exact .inr (.inr (.inr ⟨⟨c, l, (WithTop.coe_le_coe.mp h).lt_of_ne fun e ↦
        h₂ ⟨⟨c, e⟩, rfl⟩⟩, rfl⟩))
  have cohen (c) (h : S.seatOf c < p) : ((Step.cohen c : N.Step) : WithTop N.Step) ∈ L.side p :=
    ⟨WithTop.coe_le_coe.mpr h.le, by rintro ⟨_, _, e⟩; simp at e, by
      rintro ⟨c', e⟩
      exact h.ne ((congrArg S.seatOf (Step.cohen.inj (WithTop.coe_injective e))).trans c'.property)⟩
  have second (r : N.Height) (h : r ≤ p) : ((Step.second r : N.Step) : WithTop N.Step) ∈ L.side p :=
    ⟨WithTop.coe_le_coe.mpr (WithBot.coe_le_coe.mpr h), by rintro ⟨_, _, e⟩; simp at e, by
      rintro ⟨_, e⟩; simp at e⟩
  have seat (r : N.Height) (h : r ≤ p) : S.seatOf r < p :=
    (N.seat_lt r).trans_le (WithBot.coe_le_coe.mpr h)
  rintro ((rfl | rfl) | rfl | ⟨r, rfl | rfl⟩ | ⟨c, rfl⟩)
  exacts [cohen _ (seat p le_rfl), second p le_rfl, ⟨WithTop.coe_le_coe.mpr bot_le, by
    rintro ⟨_, _, e⟩; simp at e, by rintro ⟨_, e⟩; simp at e⟩,
      cohen _ (seat r (le_of_lt r.property)), second r (le_of_lt r.property), cohen c c.property.2]

/-- The steps beside the place of a height p are described by the forcing for this height and by
what stands beside it. -/
def besideDescription (p : N.Height) :
    (L.lineDescription (IsLowerSet.Iio (p : N.Place))).Further (L.side p)
      ((N.parameters P few p).forcing.prodName (S.besideHeight few p)) := by
  have ne (r : Iio p) : r.val ≠ p := ne_of_lt r.property
  have no (c : S.OtherCohenParts p) (r : N.Height) (h : r ≤ p) : c.val ≠ r :=
    fun e ↦ c.property.1 (e ▸ WithTop.coe_le_coe.mpr h)
  refine ((L.heightDescription p Iff.rfl).prod ((Description.Further.single L.nil
    (Step.beside : N.Step) (f := id) Function.surjective_id fun _ _ _ _ ↦
      PosetName.le_congr S.beside (between_before bot_le)).prod ((Description.Further.all L.nil
        (fun r : Iio p ↦ L.heightDescription r.val (PosetName.le_congr
          (N.parameters P few r).forcing (between_before (WithBot.coe_lt_coe.mpr
            r.property).le))) ?_).prod (.all L.nil (fun c : S.OtherCohenParts p ↦ .single L.nil
              (Step.cohen c.val : N.Step) (f := id) Function.surjective_id fun _ _ _ _ ↦
                PosetName.le_congr (cohenPoset (N.width (S.seatOf c.val)) (Projection.refl _) _)
                  (between_before c.property.2.le)) ?_) ?_) ?_) ?_).congr (L.side_iff p)
  · rintro i j _ (rfl | rfl) (h | h) <;> simp at h
    exacts [Subtype.ext h, Subtype.ext h]
  · exact fun h h' ↦ Subtype.ext (Step.cohen.inj (WithTop.coe_injective (h.symm.trans h')))
  · rintro _ ⟨c, rfl⟩ ⟨r, h | h⟩
    · exact no c r (le_of_lt r.property) (Step.cohen.inj (WithTop.coe_injective h))
    simp at h
  · rintro _ (⟨r, rfl | rfl⟩ | ⟨c, rfl⟩) h <;> simp at h
  rintro _ (rfl | ⟨r, rfl | rfl⟩ | ⟨c, rfl⟩) (h | h) <;> simp at h
  exacts [ne r h, ne r h, no c p le_rfl h]

end Surroundings.Continuation

end TreeProperty.PartialMemory.IndexData
