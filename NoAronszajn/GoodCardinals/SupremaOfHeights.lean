module

public import NoAronszajn.GlobalIteration.FactoringAtAPlace
public import NoAronszajn.GoodCardinals.UltrafiltersAtAPreparedCardinal
public import NoAronszajn.SingularSuccessors.GoodSingularCardinals

/-!
# Suprema of heights

Let μ be a limit of heights at an index of the global iteration. For example, μ may be the supremum
of all prepared cardinals before a height which is a limit of places. Neighbouring heights become
successors of each other in the extension by the forcing at this index, and so μ is a singular limit
of successor cardinals. What can we say about trees of height μ⁺? In this chapter we show that μ is
a good singular cardinal in the extension. This is an application of the theorem on good singular
cardinals, `FullSupportIteration.Division.isGoodSingular` in
SingularSuccessors/GoodSingularCardinals. We admit that further forcings stand beside the forcing at
the index, and that there is one more step after it, as in GlobalIteration/FactoringAtAPlace. This
will be needed for the supremum of all heights of an older index, in the presence of a bridge.

Let P be the iteration below the index. The forcing at the index is an iteration W over P, whose
steps are the preparations, what stands beside the forcing, the Cohen parts and the second
coordinates of the Mitchell-type forcings, and the last step. We have to show that the uniform
ordering F of W is suitable at μ. For this we need generic ultrafilters at cofinally many cardinals
a < μ.

**The idea.** The Mitchell-type forcings for the heights do not see each other. In F the second
coordinates are compared uniformly with respect to the Cohen parts, and the last step uniformly with
respect to everything except P and the preparations. The upshot is that in F all steps other than
the preparations are independent of each other: they see nothing but P and the preparations.

Now let w < μ. We choose a height h with ξ_h > w, and we write h+n for the n-th height after h. We
take a = ξ_h and t = ξ_{h+1}. The critical point of the embedding is ξ = ξ_{h+3}. Let P'
be P with all preparations before the one of ξ, and let L̇ be the preparation of ξ. We write F in
the form P' ∗ L̇ ∗ Ẋ ∗ Ṡ, where Ṡ is a P'-name, and then we are in the situation of
GoodCardinals/UltrafiltersAtAPreparedCardinal. What belongs to Ẋ? We take all steps
whose place comes after the place of ξ: the preparations of all cardinals after ξ, the second
coordinates for all heights after ξ, the Cohen parts whose width is larger than ξ, and the last
step. All of this is forced to be <ξ-directed closed, because the comparison is uniform. The other
steps stand beside the preparation of ξ. They belong to Ṡ, and we have to show that they are
harmless at ξ.

* What belongs to the heights before ξ has fewer than ξ elements, and the same is true of the
  forcing which stands beside the others.
* The second coordinate for ξ itself is a product with supports of size less than the predecessor
  ξ_{h+2} of ξ, and t is less than this cardinal.
* If the width of a Cohen part is less than a, then the embedding adds new Cohen conditions which
  are a-Knaster. If it is at least t, then they are <t-closed.

Only the width at h+1 lies strictly between a and t. It serves the height h+2. The
corresponding Cohen part has fewer than ξ elements, so the embedding adds no conditions there.

The other hypotheses of the theorem on good singular cardinals are verified without difficulty. At
the preparations, at the forcing which stands beside the others and at the Cohen parts the uniform
comparison is the actual one. The sets A_i consist of the second coordinates for the heights up to
the members with index at most i of a cofinal sequence of heights below μ. The partial ordering F
factors at every height, by GlobalIteration/FactoringAtAPlace, and the second coordinates and the
last step have lower bounds in the generic filter, for requests which are made by P.

## Main definitions

* `PartialMemory.IndexData.IsLimitOfHeights`: the heights less than μ are cofinal in μ.
* `PartialMemory.IndexData.Surroundings.Continuation.IsReadyAt`: what we suppose about the forcings
  which stand beside the forcing at the index, and about the last step.
* `PartialMemory.IndexData.Surroundings.Continuation.division`: the division of the steps which
  belongs to a sequence of heights.

## Main results

* `PartialMemory.IndexData.Surroundings.Continuation.splitAt`: the form P' ∗ L̇ ∗ Ẋ ∗ Ṡ.
* `PartialMemory.IndexData.Surroundings.Continuation.laterName_directedClosed` and
  `PartialMemory.IndexData.Surroundings.Continuation.side_isHarmless`: Ẋ is forced to be <ξ-directed
  closed, and every step which belongs to Ṡ is harmless.
* `PartialMemory.IndexData.Surroundings.Continuation.isSuitableAt`: F is suitable at μ.
* `PartialMemory.IndexData.Surroundings.Continuation.isGoodSingular`: μ is a good singular cardinal
  in the extension.
* `PartialMemory.IndexData.isGoodSingular`: the same for the forcing at the index alone.
-/

@[expose] public section

open Cardinal Set Order TauCeti.Forcing
open scoped Classical
universe u
noncomputable section

namespace TreeProperty
open Posets Iterations

namespace PartialMemory.IndexData
open CohenByNames FullSupportIteration SmallSupport
variable {K : Type u} [LinearOrder K]

/-! ### Limits of heights

We collect what we need about the cardinals. If a height is less than a limit μ of heights, then so
is the next height.
-/

/-- Say that μ is a *limit of heights* if and only if the heights less than μ are cofinal in μ. -/
def IsLimitOfHeights (N : IndexData K) (μ : Cardinal.{u}) : Prop :=
  ∀ w < μ, ∃ p : N.Height, w < (N.prep p).ξ ∧ (N.prep p).ξ < μ

variable {N : IndexData K} {μ χ : Cardinal.{u}}

section
variable [WellFoundedLT K] [NoMaxOrder K]

/-- The n-th height after p. -/
def up (p : N.Height) : ℕ → N.Height
  | 0 => p
  | n+1 => (exists_covBy_of_wellFoundedLT (not_isMax (up p n))).choose

/-- These heights are immediate successors of each other. -/
theorem covBy_up (p : N.Height) (n : ℕ) :
    ((up p n : N.Height) : N.Place) ⋖ (up p (n+1) : N.Height) :=
  WithBot.coe_covBy_coe.mpr (exists_covBy_of_wellFoundedLT (not_isMax (up p n))).choose_spec

/-- They form an increasing sequence. -/
theorem up_lt {p : N.Height} {m n : ℕ} (h : m < n) :
    ((up p m : N.Height) : N.Place) < (up p n : N.Height) :=
  strictMono_nat_of_lt_succ (f := fun n ↦ ((up p n : N.Height) : N.Place))
    (fun n ↦ (covBy_up p n).lt) h

/-- None of them comes before p. -/
theorem le_up (p : N.Height) : ∀ n, (p : N.Place) ≤ (up p n : N.Height)
  | 0 => le_rfl
  | n+1 => (up_lt (m := 0) n.succ_pos).le

/-- A place comes before the (n+1)-st height after p if and only if it is at most the n-th one. -/
theorem lt_up_iff {p : N.Height} {n : ℕ} (i : N.Place) :
    i < (up p (n+1) : N.Height) ↔ i ≤ (up p n : N.Height) :=
  (covBy_up p n).lt_iff_le_left

/-- Let the height q be at least the (n+1)-st height after p. Then the width for q belongs to a
place which is at least the n-th height after p, unless q is a limit. -/
theorem seat_eq_or {p q : N.Height} {n : ℕ} (h : ¬q < up p (n+1)) :
    N.seat q = ⊥ ∨ ((up p n : N.Height) : N.Place) ≤ N.seat q := by
  rcases N.covBy_or_limit q with ⟨r, e⟩ | e
  · rw [seat_of_covBy e]
    exact .inr (e.le_of_lt ((covBy_up p n).lt.trans_le (WithBot.coe_le_coe.mpr (not_lt.mp h))))
  exact .inl (seat_of_limit e)

end

namespace IsLimitOfHeights
variable (lim : N.IsLimitOfHeights μ)
include lim

/-- If a height is less than μ, then so is the n-th height after it. -/
theorem up_lt [WellFoundedLT K] [NoMaxOrder K] {p : N.Height} (h : (N.prep p).ξ < μ) :
    ∀ n, (N.prep (up p n : N.Height)).ξ < μ
  | 0 => h
  | n+1 => by
    obtain ⟨q, l, hq⟩ := lim _ (up_lt h n)
    exact (N.ξ_mono (not_lt.mp fun g : (q : N.Place) < (up p (n+1) : N.Height) ↦
      (N.ξ_strictMono.lt_iff_lt.mp l).not_ge ((lt_up_iff _).mp g))).trans_lt hq

/-- A limit of heights is a strong limit cardinal, since the heights are inaccessible. -/
theorem isStrongLimit (ne : μ ≠ 0) : μ.IsStrongLimit := ⟨ne, fun x hx ↦ by
  obtain ⟨p, l, hp⟩ := lim x hx
  exact ((N.prep p).high.isStrongLimit.isStrongPrelimit l).trans hp⟩

/-- If the prepared cardinals are less than the inaccessible cardinal χ, then so is μ. -/
theorem lt (T : N.HasLargeCardinals χ) : μ < χ := by
  refine lt_of_le_of_lt (le_of_not_gt fun h ↦ ?_) (Cardinal.iSup_lt_of_lt_cof_ord
    (f := fun j : N.Place ↦ (N.prep j).ξ) ((N.card_place_lt.trans ((N.prep ⊥).b_lt.trans
      (T.below ⊥))).trans_eq T.high.isRegular.cof_ord.symm) T.below)
  obtain ⟨p, l, _⟩ := lim _ h
  exact (le_ciSup (f := fun j : N.Place ↦ (N.prep j).ξ) bddAbove_of_small (p : N.Place)).not_gt l

/-- There is a cofinal sequence of heights below μ whose length is the cofinality of μ. -/
theorem exists_sequence (inf : ℵ₀ ≤ μ) : ∃ g : Idx μ.ord.cof → N.Height,
    (∀ t, (N.prep (g t)).ξ < μ) ∧ ∀ w < μ, ∃ t, w < (N.prep (g t)).ξ := by
  obtain ⟨f, cf⟩ := cofinal_list inf
  choose g hg below using fun t ↦ lim _ (mk_predecessors_lt μ (f t))
  refine ⟨g, below, fun w hw ↦ ?_⟩
  obtain ⟨x, hx⟩ := exists_le_card_Iio hw
  obtain ⟨t, ht⟩ := cf x
  exact ⟨t, (hx.trans (mk_le_mk_of_subset (Iio_subset_Iio ht.le))).trans_lt (hg t)⟩

end IsLimitOfHeights

/-- If p is a limit of places, then the supremum of the prepared cardinals before p is a limit of
heights. -/
theorem isLimitOfHeights_supBefore {p : N.Height} (h : IsSuccPrelimit (p : N.Place)) :
    N.IsLimitOfHeights (N.supBefore p) := fun _ hw ↦ by
  obtain ⟨q, hq⟩ := exists_lt_of_lt_ciSup' hw
  obtain ⟨r, l, hr⟩ := h.lt_iff_nonempty_Ioo.mp q.property
  obtain ⟨r, rfl⟩ := WithBot.ne_bot_iff_exists.mp (ne_bot_of_gt l)
  exact ⟨r, hq.trans (N.ξ_strictMono l), ξ_lt_supBefore h hr⟩

namespace Surroundings.Continuation
variable [WellFoundedLT K] {P : Type u} [Preorder P] [OrderTop P] {S : N.Surroundings P}
    {few : #P < (N.prep ⊥).a} (L : S.Continuation few)

/-! ### The iteration around a prepared cardinal

Let j be a place. The iteration with uniform comparison consists of P with the preparations before
j, of the preparation at j, and of the other steps. These are divided into two parts. The *later*
steps are those whose place comes after j. We regard them as an iteration over P with the
preparations up to j. In order to see that it is forced to be <ξ_j-directed closed, we consider the
place j' after j. A later step sees P with the preparations before its own place, which projects to
P with the preparations before j', and it has lower bounds for fewer than ξ_j requests over the
latter.

The steps up to j which are not preparations stand *beside* the preparation at j. Each of them sees
only P and certain preparations before j. So their product is a name over P with the preparations
before j, as in GlobalIteration/FactoringAtAPlace. The upshot is that the iteration with uniform
comparison is described by P' ∗ L̇ ∗ Ẋ ∗ Ṡ, where P' is P with the preparations before j, L̇ is the
preparation at j, Ẋ consists of the later steps, and Ṡ is this product.
-/

/-- The steps whose place comes after j. -/
def later (j : N.Place) : Set (WithTop N.Step) := {k | (j : WithTop N.Place) < L.place k}

/-- They are different from the preparations up to j. -/
theorem later_disjoint (j : N.Place) : ∀ k ∈ L.later j, k ∉ L.lines (Iic j) := by
  rintro k h ⟨i, l, rfl⟩
  exact (WithTop.coe_lt_coe.mp h).not_ge l

/-- What the later steps see uniformly depends only on the preparations up to j and on these steps
themselves. -/
theorem later_isClosed (j : N.Place) : ∀ k ∈ L.later j, ∀ {w q q'},
    (∀ i ∈ L.lines (Iic j) ∪ L.later j, q i = q' i) → L.uniform.see k w q = L.uniform.see k w q' :=
  fun k _ w q q' e ↦ by
    rw [uniform_see, uniform_see]
    exact onLine_congr fun i _ ↦ e (Step.line i : N.Step) ((le_or_gt i j).imp
      (fun h ↦ ⟨i, h, rfl⟩) WithTop.coe_lt_coe.mpr)

/-- The later steps, as a name over P with the preparations up to j. -/
def laterName (j : N.Place) : PosetName ((N.prep j).name (N.Before P j)).TwoStep
    (∀ k : L.later j, WithLast (S.Values few) L.Z k) :=
  ((ofLines (L.uptoDescription j)).over _ (L.later_isClosed j) L.nil (L.later_disjoint j)).toName

/-- This name is forced to be <ξ_j-directed closed. -/
theorem laterName_directedClosed {j j' : N.Place} (next : j ⋖ j')
    (bd : HasLowerBounds (N.prep j).ξ (L.part ⊤).take L.name) :
    (L.laterName j).IsDirectedClosed (N.prep j).ξ := by
  let e := nextIso (P := P) next
  let _ : OrderTop ((N.prep j).name (N.Before P j)).TwoStep :=
    { top := e ⊤, le_top := fun z ↦ e.symm_apply_le.mp le_top }
  have after (k : L.later j) := N.next_le next k.property
  -- What a later step sees projects to P with the preparations before j'.
  refine ((ofLines (L.uptoDescription j)).over_hasLowerBounds _ _ _ _ (π := .refl _)
    (fun k ↦ (N.forget (after k)).comp (projectionOfIso e)) (fun k w q ↦ ?_) fun k ↦
      ((L.hasBounds bd k k.property).over _).initial (L.part k)).bounds fun k ↦ L.nil k
  exact (congrArg (fun x ↦ e (N.forget (after k) x)) (L.uniform_see k w q)).trans ((congrArg e
    (UniformIteration.restrict_restrict (N.below_mono (after k)) _)).trans (nextIso_before next))

/-- The iteration with uniform comparison is described by P' ∗ L̇ ∗ Ẋ ∗ Ṡ. -/
def splitAt (j : N.Place) : L.uniform.Description univ ((L.sideName j).pull
    ((L.laterName j).fst.comp ((N.prep j).name (N.Before P j)).fst)).TwoStep :=
  (((ofLines (L.uptoDescription j)).twoStep (Description.overFurther _ _ _ _ _)
    (L.later_disjoint j)).twoStep ((L.sideDescription j).pull _ fun _ _ ↦ rfl)
      (fun _ h h' ↦ h'.elim (fun ⟨i, _, e⟩ ↦ h.2 ⟨i, trivial, e⟩) h.1.not_gt)).congr fun k ↦
        ⟨fun _ ↦ (le_or_gt (L.place k) j).elim (fun h ↦ (L.place_le_iff.mp h).imp_left .inl)
          (.inl ∘ .inr), fun _ ↦ trivial⟩

/-! ### What stands beside is harmless

We take a height h, and we write h+n for the n-th height after h. Let a, t and ξ be the cardinals
which belong to h, h+1 and h+3. For the Cohen part of a height p we distinguish three
cases. If p < h+3, then it is small. Otherwise its width belongs to the smallest place
or to a place at least h+2. In the first case the width is less than a, and in the
second it is larger than t.
-/

/-- Let h be a height such that the width of the additional Cohen part belongs to a place up to h,
and let the partial ordering beside the forcing at the index have at most θ conditions. Then every
step beside the preparation at h+3 is harmless. -/
theorem side_isHarmless [NoMaxOrder K] {h : N.Height} (hs : S.seat ≤ h) (hB : #S.B ≤ (N.prep ⊥).ξ)
    (k : L.besides (up h 3 : N.Height)) :
    IsHarmless (N.prep (up h 1 : N.Height)).ξ (N.prep h).ξ (N.prep (up h 3 : N.Height)).ξ
      (UniformIteration.root (P := P)) ((L.uniform.R k).pull (N.forget k.property.1)) := by
  let g : N.Height := up h 3
  have one : 1 < (N.prep h).ξ := one_lt_aleph0.trans (N.prep h).high.aleph0_lt
  have inf := (N.prep h).high.aleph0_lt.le
  have hg : (h : N.Place) < g := up_lt (m := 0) (by omega)
  -- A step with fewer than ξ conditions is harmless.
  have small (k : N.Step) (l : S.place k ≤ g) (e : #(S.Values few k) < (N.prep g).ξ) :
      IsHarmless (N.prep (up h 1 : N.Height)).ξ (N.prep h).ξ (N.prep g).ξ
        (UniformIteration.root (P := P))
          ((L.uniform.R k).pull (N.forget (P := P) (WithTop.coe_le_coe.mpr l))) :=
    .small (((S.canCorrectNames few k).initial (S.part few k)).pull _) e one
  match k with
  | ⟨⊤, u, _⟩ => exact ((WithTop.coe_lt_top _).not_ge u).elim
  | ⟨(.line i : N.Step), _, v⟩ => exact (v ⟨i, trivial, rfl⟩).elim
  | ⟨(.beside : N.Step), u, _⟩ =>
    exact .small ((S.refines.initial (.refl _)).pull _)
      (hB.trans_lt (N.ξ_strictMono (WithBot.bot_lt_coe g))) one
  | ⟨(.second p : N.Step), u, _⟩ =>
    rcases (WithTop.coe_le_coe.mp u).lt_or_eq with l | e
    · exact small (.second p) l.le ((card_second few p).trans_lt (N.ξ_strictMono l))
    obtain rfl : p = g := WithBot.coe_injective e
    have harmless := IsHarmless.secondCoordinate (N.parameters P few g) (N.ξ_le_pred
      (up_lt (p := h) (m := 1) (n := 3) (by omega))) (N.ξ_le_pred hg) one
        (UniformIteration.root (P := P)) (N.parameters P few g).cohen_top
    exact harmless.pull (N.forget u)
  | ⟨(.cohen q : N.Step), u, _⟩ =>
    have u' : S.seatOf q ≤ g := WithTop.coe_le_coe.mp u
    have sB := letters (L := N.Before P (S.seatOf q)) (N.prep _).high.isStrongLimit
      ((N.card_before_lt few (S.seatOf q)).trans (N.prep _).below)
    have cohen (c) := (IsHarmless.cohen (N.width_reg (S.seatOf q)) inf ((N.width_lt _).trans_le
      (N.ξ_mono u')) (sB.trans_le (N.ξ_mono u')) (t := (N.prep (up h 1 : N.Height)).ξ) c
        (.refl _) (UniformIteration.root (P := P)) (Idx (N.size S.κ q))).pull (N.forget u)
    have low (l : S.seatOf q ≤ h) := cohen (.inr ⟨(N.width_lt _).trans_le (N.ξ_mono l),
      sB.trans_le (N.ξ_mono l)⟩)
    match q with
    | ⊤ => exact low hs
    | (p : N.Height) =>
      by_cases l : p < g
      · exact small (.cohen p) u' ((card_cohen_height few p).trans_lt
          (N.ξ_strictMono (WithBot.coe_lt_coe.mpr l)))
      rcases seat_eq_or l with e | l
      · exact low (e.trans_le bot_le)
      have l : (N.prep (up h 1 : N.Height)).ξ ≤ N.width (N.seat p) :=
        (N.ξ_lt_width ((up_lt (by omega)).trans_le l)).le
      exact cohen (.inl ⟨l, (N.ξ_mono (up_lt (m := 0) one_pos).le).trans l⟩)

/-! ### Short sequences

Let b be the first of the cardinals which belong to the preparations. We suppose that P has fewer
than b elements. All steps are closed enough, and therefore the forcing adds no new sequences of
length less than b to the extension by P. This is true for the actual comparison and for the uniform
one.
-/

/-- What we suppose about the surroundings and about the last step, for a limit μ of heights. Here ξ
is the smallest prepared cardinal, and b is the closure of its preparation. -/
structure IsReadyAt (μ χ : Cardinal.{u}) : Prop where
  /-- The width of the additional Cohen part belongs to a prepared cardinal less than μ, and it has
  fewer than χ coordinates. -/
  seat : (N.prep S.seat).ξ < μ
  coordinates : S.κ < χ
  /-- What stands beside the forcing has at most ξ conditions, its term forcing is ξ-Knaster, and it
  is forced to be <b-directed closed. -/
  small : #S.B ≤ (N.prep ⊥).ξ
  thin : IsKnasterAt (N.prep ⊥).ξ S.beside.TermForcing
  closed : S.beside.IsDirectedClosed (N.prep ⊥).b
  /-- The last step has fewer than χ conditions, and it has lower bounds in the generic filter, for
  fewer than μ requests over P with all preparations. -/
  size : #L.Z < χ
  bounds : HasLowerBoundsInFilter μ (L.part ⊤).take L.name

section
variable (cl : S.beside.IsDirectedClosed (N.prep ⊥).b)
    (bd : HasLowerBounds (N.prep ⊥).b (L.part ⊤).take L.name)
include cl bd

/-- The iteration adds no new sequences of length less than b. -/
theorem iteration_addsNoSequences (few_b : #P < (N.prep ⊥).b) :
    AddsNoSequences L.iteration.toName.fst (N.prep ⊥).b :=
  addsNoSequences_of_small_base _ (N.prep ⊥).reg few_b (L.directedClosed cl bd)

/-- The same is true for uniform comparison. -/
theorem uniform_addsNoSequences (few_b : #P < (N.prep ⊥).b) :
    AddsNoSequences L.uniform.toName.fst (N.prep ⊥).b :=
  addsNoSequences_of_small_base _ (N.prep ⊥).reg few_b ((hasLowerBounds (π := .refl P)
    L.root_see L.nil fun k ↦ (L.hasBounds_first cl bd k).initial (L.part k)).bounds L.nil)

end

/-! ### The uniform ordering is suitable

Now we put the parts together. The generic ultrafilter at a height h exists by
`PartialMemory.Preparation.exists_ultrafilterData`, applied to the preparation at h+3.
The two factorizations are at h and h+1.
-/

section
variable {L} {χ μ : Cardinal.{u}} (T : N.HasLargeCardinals χ) (H : L.IsReadyAt μ χ)
include T H

/-- The iteration with uniform comparison factors at every prepared cardinal ξ_j ≤ μ, in the
presence of any partial ordering with the ξ_j-chain condition. -/
theorem factors {j : N.Place} (hj : (N.prep j).ξ ≤ μ) {Z : Type u} [Preorder Z]
    (cc : ChainCondition (N.prep j).ξ Z) :
    FactorsUpToProjection (N.prep j).ξ L.uniform.toName.TwoStep Z :=
  L.uniform_factorsBeside (H.bounds.weak.mono hj) T.measurable H.thin cc

variable (few_b : #P < (N.prep ⊥).b) (cof : μ.ord.cof < (N.prep ⊥).b)
include few_b cof

/-- Let h be a height such that h+3 is less than μ, and such that the width of the additional Cohen
part belongs to a place up to h. Then the iteration with uniform comparison has a generic
ultrafilter at the cardinal of h. -/
theorem hasGenericUltrafilterAt [NoMaxOrder K] (μχ : μ < χ) {h : N.Height} (hs : S.seat ≤ h)
    (hμ : (N.prep (up h 3 : N.Height)).ξ < μ) :
    HasGenericUltrafilterAt μ (N.prep h).ξ L.uniform.toName.TwoStep := by
  let g : N.Height := up h 3
  let d := L.splitAt g
  have lμ {i : N.Place} (l : i ≤ g) : (N.prep i).ξ ≤ μ := (N.ξ_mono l).trans hμ.le
  have b₀ : (N.prep ⊥).b < (N.prep h).ξ := (N.b_mono h).trans_lt (N.prep h).b_lt
  have hg : (h : N.Place) < g := up_lt (m := 0) (by omega)
  obtain ⟨R⟩ := (N.prep g).exists_ultrafilterData (N.Before P g) (N.card_before_lt few g)
    T.high.isStrongLimit (T.super g)
    (L.laterName_directedClosed (covBy_up h 3) (H.bounds.weak.mono (lμ le_rfl)))
    (mk_pi_lt T.high ((mk_set_le _).trans_lt (card_withTop_step_lt.trans
      ((N.prep ⊥).below.trans (T.below ⊥)))) fun
        | ⟨⊤, _⟩ => H.size
        | ⟨(k : N.Step), _⟩ => S.card_values_lt few T.high T.below (H.small.trans_lt (T.below ⊥))
            H.coordinates k)
    ((mk_ord_toType _).trans_lt (T.high.isStrongLimit.isSuccLimit.succ_lt μχ))
    (.family (N.prep h).high.isRegular (N.ξ_mono hg.le) ((mk_set_le _).trans_lt
      (card_withTop_step_lt.trans_le ((N.a_mono _).trans (N.prep h).below.le)))
        fun k ↦ L.side_isHarmless hs H.small k)
    d.restrict d.restrict_onto d.restrict_le_iff.mp
    (N.prep h).high (t := (N.prep (up h 1 : N.Height)).ξ)
    (N.ξ_strictMono (up_lt (m := 0) (by omega)))
    (N.ξ_lt_b (up_lt (by omega))).le (lμ le_rfl) (cof.trans b₀) (few_b.trans b₀)
    (η := L.uniform.toName.fst) (fun _ ↦ rfl) fun I X sI ↦ L.uniform_addsNoSequences H.closed
      (H.bounds.weak.mono (b₀.le.trans (lμ hg.le))) few_b I X (sI.trans_le (succ_le_of_lt cof))
  have room (n : ℕ) (hn : n < 3) : FactorsBesideKnaster (N.prep h).ξ (N.prep (up h n : N.Height)).ξ
      L.uniform.toName.TwoStep := fun Y _ ty ↦
    factors T H (lμ (up_lt hn).le) ((ty.grows (N.ξ_mono (le_up h n))).cc (N.prep _).high)
  exact ⟨_, ⟨R⟩, room 0 (by omega), room 1 (by omega)⟩

variable (lim : N.IsLimitOfHeights μ)
include lim

/-- The iteration with uniform comparison is suitable at every limit μ of heights, if P has fewer
than b elements and the cofinality of μ is less than b. -/
theorem isSuitableAt [NoMaxOrder K] : IsSuitableAt L.uniform.toName.TwoStep μ := by
  have sl := lim.isStrongLimit (ne_bot_of_gt H.seat)
  have b₀ : (N.prep ⊥).b < μ := ((N.b_mono _).trans_lt (N.prep _).b_lt).trans H.seat
  exact {
    strong := sl
    sing := cof.trans b₀
    safe := preservesRegular_succ sl.aleph0_le (cof.trans b₀) fun w hw ↦ by
      obtain ⟨p, l, hp⟩ := lim w hw
      exact ⟨_, l, hp.le, factors T H hp.le (N.unit_chainCondition p)⟩
    short := AddsNoSequences.hasFewShortSequences (η := L.uniform.toName.fst) (fun I X sI ↦
      L.uniform_addsNoSequences H.closed (H.bounds.weak.mono b₀.le) few_b I X
        (sI.trans_le (succ_le_of_lt cof))) sl (cof.trans b₀) (few_b.trans b₀)
    cuts := fun w hw ↦ by
      obtain ⟨h, l, hμ⟩ := lim _ (max_lt hw H.seat)
      exact ⟨_, (le_max_left _ _).trans_lt l, hμ, hasGenericUltrafilterAt T H few_b cof (lim.lt T)
        (N.ξ_strictMono.lt_iff_lt.mp ((le_max_right _ _).trans_lt l)).le (lim.up_lt hμ 3)⟩ }

end

/-! ### The theorem

We divide the steps, in the sense of SingularSuccessors/UniformComparison. At all steps except for
the second coordinates and the last step the uniform comparison is the actual one, and every step
sees only P and the preparations, as far as uniform comparison is concerned. Now let g be a cofinal
sequence of heights below μ, of length cof μ. For y < cof μ let A_y consist of the second
coordinates for all heights up to g(t), for some t ≤ y. There are fewer than μ functions on A_y,
since the values at a height p belong to a set of size at most ξ_p. And the forcing factors steadily
at every height p less than μ: if g(t) is larger than p, then all second coordinates outside of A_t
and the last step are put into the closed factor.
-/

/-- The division of the steps which belongs to a sequence g of heights. -/
def division {δ : Cardinal.{u}} (ne : Nonempty (Idx δ)) (g : Idx δ → N.Height) :
    L.iteration.Division L.part δ where
  base := {k | k ≠ ⊤ ∧ ∀ p, k ≠ (Step.second p : N.Step)}
  sees k w q q' h := (L.uniform_see k w q).trans ((onLine_congr fun i _ ↦ h (Step.line i : N.Step)
    ⟨WithTop.coe_ne_top, fun _ ↦ by simp⟩).trans (L.uniform_see k w q').symm)
  same k hk _ _ _ h := by
    match k with
    | ⊤ => exact (hk.1 rfl).elim
    | (.second p : N.Step) => exact (hk.2 p rfl).elim
    | (.beside : N.Step) | (.line _ : N.Step) | (.cohen _ : N.Step) => exact h
  A y := {k | ∃ p : N.Height, k = (Step.second p : N.Step) ∧ ∃ t ≤ y, p ≤ g t}
  mono _ _ l _ := fun ⟨p, e, t, ht, h⟩ ↦ ⟨p, e, t, ht.trans l, h⟩
  disjoint _ _ := fun ⟨p, e, _⟩ h ↦ h.2 p e
  closed := by
    rintro _ _ ⟨p, rfl, _⟩ w q q' h
    exact see_congr (few := few) (k := .second p) (fun i _ ↦ h (Step.line i : N.Step)
      ⟨WithTop.coe_ne_top, fun _ ↦ by simp⟩) fun r _ ↦ h (Step.cohen r : N.Step)
        ⟨WithTop.coe_ne_top, fun _ ↦ by simp⟩
  nonempty := ne

/-- Let μ be a limit of heights at an index with sufficiently large cardinals, where P has fewer
than b elements and cof μ < b, and suppose the hypotheses in `IsReadyAt` on the forcings beside the
forcing at the index and on the last step. Then μ is a good singular cardinal in the extension by
all steps. -/
theorem isGoodSingular [NoMaxOrder K] {χ μ : Cardinal.{u}} {B : Type u}
    [CompleteBooleanAlgebra B] (T : N.HasLargeCardinals χ) (H : L.IsReadyAt μ χ)
    (few_b : #P < (N.prep ⊥).b) (cof : μ.ord.cof < (N.prep ⊥).b) (lim : N.IsLimitOfHeights μ)
    (m : CompletionMap L.iteration.toName.TwoStep B) : IsGoodSingular B μ := by
  have sl := lim.isStrongLimit (ne_bot_of_gt H.seat)
  have b₀ : (N.prep ⊥).b < μ := ((N.b_mono _).trans_lt (N.prep _).b_lt).trans H.seat
  have bd := H.bounds.weak.mono b₀.le
  have reg := isRegular_cof (isSuccLimit_ord sl.aleph0_le)
  obtain ⟨g, below, cofinal⟩ := lim.exists_sequence sl.aleph0_le
  have ne : Nonempty (Idx μ.ord.cof) := nonempty_ord_toType reg.pos.ne'
  refine (L.division ne g).isGoodSingular L.canCorrectNames (fun y ↦ ?_)
    (fun _ ↦ UniformIteration.root) L.root_see few_b (fun k hk ↦ ?_)
    (fun I X sI ↦ L.iteration_addsNoSequences H.closed bd few_b I X
      (sI.trans_le (succ_le_of_lt cof))) (fun v hv ↦ ?_) cof b₀.le
    (isSuitableAt T H few_b cof lim) m
  -- First we count the functions on A y. There is a height p above all g t with t ≤ y, and the
  -- values at the steps in A y belong to sets with fewer than ξ_p elements.
  · let f (t : Iic y) := (N.prep (g t)).ξ
    have short := card_Iic_lt reg.aleph0_le y
    obtain ⟨p, l, hp⟩ := lim _ (Cardinal.iSup_lt_of_lt_cof_ord (f := f) short fun t ↦ below t)
    refine (mk_pi_lt (N.prep p).high ((mk_subtype_le _).trans_lt (card_withTop_step_lt.trans_le
      ((N.a_mono p).trans (N.prep p).below.le))) fun i ↦ ?_).le.trans hp.le
    obtain ⟨_, q, rfl, t, ht, hq⟩ := i
    exact (card_second few q).trans_lt (((N.ξ_mono (WithBot.coe_le_coe.mpr hq)).trans
      (le_ciSup (f := f) bddAbove_of_small ⟨t, ht⟩)).trans_lt l)
  -- The second coordinates and the last step have lower bounds in the generic filter, for requests
  -- over P.
  · match k with
    | ⊤ => exact (H.bounds.mono b₀.le).over _
    | (Step.second q : N.Step) =>
      exact ((N.parameters P few q).second_hasLowerBoundsInFilter _).mono
        ((N.prep ⊥).b_lt.le.trans (N.ξ_le_pred (WithBot.bot_lt_coe q)))
    | (Step.beside : N.Step) | (Step.line _ : N.Step) | (Step.cohen _ : N.Step) =>
      exact (hk ⟨WithTop.coe_ne_top, fun _ ↦ by simp⟩).elim
  -- The uniform ordering factors steadily at every height p less than μ. If g t is larger than p,
  -- then the second coordinates outside of A t and the last step do not belong to the steps up to
  -- p, and so their values depend only on the closed factor.
  obtain ⟨p, l, hp⟩ := lim v hv
  obtain ⟨t, ht⟩ := cofinal _ hp
  refine ⟨_, l, hp.le, (N.prep p).high.isRegular, fun x ↦ ?_⟩
  have bp := H.bounds.weak.mono hp.le
  obtain ⟨z, hz⟩ := (L.uniformCover (j := p)).dense x
  refine ⟨_, _, _, _, (L.uniformCover (j := p)).onto, z, hz, closed_pi fun k ↦
    L.uniformTerm_isLtClosed bp (not_le.mp k.property), (L.uniformUpto_isKnasterAt T.measurable
      H.thin).cc (N.prep p).high, fun q ↦ ⟨t, fun k hk hb l l' ↦ ?_⟩⟩
  have out : k ∉ {k | L.place k ≤ (p : N.Place)} := by
    match k with
    | ⊤ => exact fun h ↦ (WithTop.coe_lt_top (p : N.Place)).not_ge h
    | (Step.second q : N.Step) =>
      exact fun h ↦ hk ⟨q, rfl, t, le_rfl, WithBot.coe_le_coe.mp
        ((WithTop.coe_le_coe.mp h).trans (N.ξ_strictMono.lt_iff_lt.mp ht).le)⟩
    | (Step.beside : N.Step) | (Step.line _ : N.Step) | (Step.cohen _ : N.Step) =>
      exact (hb ⟨WithTop.coe_ne_top, fun _ ↦ by simp⟩).elim
  exact ((L.uniformUpto p).cover_onto out).trans ((L.uniformUpto p).cover_onto out).symm

end Surroundings.Continuation

/-! ### The forcing at an index alone

If nothing stands beside the forcing at the index, and if there is no further step, then the
iteration of the steps is the forcing at the index. This is the case which is needed for the suprema
of the heights before a given one.
-/

/-- Let μ be a limit of heights at an index with sufficiently large cardinals, where P has fewer
than b elements and cof μ < b. Then μ is a good singular cardinal in the extension by the forcing at
this index. -/
theorem isGoodSingular [WellFoundedLT K] [NoMaxOrder K] {P : Type u} [Preorder P] [OrderTop P]
    {χ μ : Cardinal.{u}} {B : Type u} [CompleteBooleanAlgebra B] (T : N.HasLargeCardinals χ)
    (few : #P < (N.prep ⊥).a) (few_b : #P < (N.prep ⊥).b) (lim : N.IsLimitOfHeights μ) (ne : μ ≠ 0)
    (cof : μ.ord.cof < (N.prep ⊥).b) (m : CompletionMap (N.name P few).TwoStep B) :
    IsGoodSingular B μ := by
  have one : #PUnit.{u+1} < (N.prep ⊥).ξ := mk_punit.trans_lt (N.one_lt ⊥)
  obtain ⟨p, _, hp⟩ := lim 0 (pos_iff_ne_zero.mpr ne)
  exact ((Surroundings.none N P).alone few).isGoodSingular T {
    seat := (N.ξ_mono bot_le).trans_lt hp
    coordinates := T.high.pos
    small := one.le
    thin := N.onePoint_isKnasterAt P
    closed := fun _ _ _ _ _ _ ↦ ⟨⟨⟩, fun _ _ _ ↦ le_rfl⟩
    size := one.trans (T.below ⊥)
    bounds := fun _ _ _ _ _ _ _ _ _ _ _ _ ↦ ⟨⟨⟩, fun _ _ _ _ ↦ le_rfl, fun _ ↦ le_rfl⟩ }
      few_b cof lim (congrCompletion (N.nameIso P few).symm m)

end PartialMemory.IndexData

end TreeProperty
