module

public import NoAronszajn.GlobalIteration.PlacesAndHeights
public import NoAronszajn.GlobalIteration.RearrangingTheSteps

/-!
# The forcing at one index

Let P be a partial ordering with few elements; in the global iteration this will be the part which
comes before a given index. In this chapter we define the forcing at the index. In
GlobalIteration/PlacesAndHeights we have already seen what it consists of. Every cardinal ξ_p is
prepared, where p runs through all places, and for every height ξ_p there is a Mitchell-type forcing
M(β,τ,ξ_p). It is convenient to divide the latter into its Cohen part and its second coordinate. So
there are three kinds of steps:

* the preparation at the place p, which is defined over P and the preparations before p;
* the Cohen part for the height p, whose conditions have names over P and the preparations before q
  as values, where q is the place to which the width of this Cohen part belongs;
* the second coordinate for the height p, which is defined over P, the preparations before p, and
  the Cohen part for p.

All of them together are an iteration with full support in the sense of
Forcing/FullSupportIterations.

**The idea.** We assign a *place* to every step: to a preparation its own place, to a Cohen part the
place of its width, and to a second coordinate the height to which it belongs. What a step sees then
has an initial part of a very simple form, namely P with the preparations before the place of the
step. If we compare the conditions of a step only by means of this initial part, then we say that
they are compared *uniformly*. For the preparations and the Cohen parts nothing is changed. For a
second coordinate it means that x extends y if this is forced no matter what the Cohen part is. The
upshot is that, with respect to uniform comparison, all steps other than the preparations are
independent of each other.

The place of a step also tells us how the step looks from a prepared cardinal ξ_j. If its place
comes after j, then there are lower bounds for fewer than ξ_j requests which are made by P and the
preparations. If its place is at most j, and if it is not a preparation, then its term forcing is
ξ_j-Knaster. This is all that we have to know about the steps when we factor the forcing in
GlobalIteration/FactoringAtAPlace.

Why does this chapter speak about surroundings? The forcing at an index is not always alone. A
bridge, that is, a further Mitchell-type forcing which joins two indices, stands beside it, or even
a bridge and the forcings of all later indices, in which case one more Cohen part has to be taken
out of the bridge. We do not want to repeat our arguments for these cases. So we allow from the
beginning that two further steps stand beside the others: a name for a partial ordering over P,
which belongs to the smallest place, and a Cohen part whose width belongs to an arbitrary place and
which has no coordinates at all or inaccessibly many. Everything else which happens after the
forcing at the index is put into one last step, which is defined over all the others. We call it a
*continuation*. If there is nothing in the surroundings, and if the last step is trivial, then the
iteration of all steps is the forcing at the index itself.

One more point needs care. In the global iteration the conditions of the forcing at an index have to
form a set of the ground model which does not depend on P. But a Cohen condition is a partial
function whose values are names over P and certain preparations, and such names occur in the second
coordinates, too. Fortunately there are equally many conditions over every P. So we choose a
bijection between the conditions over P and those over the partial ordering with one element, and we
use the latter as codes for the conditions over P. This is done at the very end, when we define the
forcing at an index, and it does not concern the steps.

## Main definitions

* `PartialMemory.IndexData.Step`: the steps of the forcing at one index and its surroundings.
* `PartialMemory.IndexData.Surroundings`: what stands beside the forcing at one index.
* `PartialMemory.IndexData.Surroundings.Values`: the conditions of a step.
* `PartialMemory.IndexData.Surroundings.place`: the place of a step.
* `PartialMemory.IndexData.Surroundings.iteration`: the iteration of all steps.
* `PartialMemory.IndexData.Surroundings.part`: P with the preparations before the place of a step,
  as an initial part of what the step sees.
* `PartialMemory.IndexData.Surroundings.Continuation`: one more step after all the others.
* `PartialMemory.IndexData.name`, `PartialMemory.IndexData.forcing`: the forcing at one index, as a
  name over P, and as a uniform forcing in the sense of PreparedCardinals/UniformIterations.

## Main results

* `PartialMemory.IndexData.Surroundings.hasBounds`: a step whose place comes after j has lower
  bounds for fewer than ξ_j requests.
* `PartialMemory.IndexData.Surroundings.isKnasterAt`: the term forcing of a step whose place is at
  most j is ξ_j-Knaster, if the step is not a preparation.
* `PartialMemory.IndexData.Surroundings.Continuation.directedClosed`,
  `PartialMemory.IndexData.name_directedClosed`: the iteration of all steps, and in particular the
  forcing at one index, is forced to be <b-directed closed, where b is the smallest cardinal which
  belongs to the index.
* `PartialMemory.IndexData.nameIso`: P with this forcing is isomorphic to the iteration of the
  steps.
* `PartialMemory.IndexData.card_forcing_lt`: a bound for the number of its conditions.
-/

@[expose] public section

open Cardinal Set Order TauCeti.Forcing
open scoped Classical
universe u
noncomputable section

namespace TreeProperty

namespace PartialMemory.IndexData
open Posets Iterations CohenByNames UniformIteration
open FullSupportIteration (WithLast)
variable {K : Type u} [LinearOrder K]

/-! ### The steps

The steps are arranged in the following order: first the preparations, then the additional partial
ordering, then the Cohen parts, and finally the second coordinates. The additional Cohen part is
indexed by ⊤.
-/

/-- The steps of the forcing at one index and its surroundings: the preparations; a partial ordering
which stands beside the forcing; the Cohen parts for the heights and one more, which belongs to ⊤;
and the second coordinates for the heights. -/
inductive Step (N : IndexData K) : Type u
  | line (i : N.Place) : Step N
  | beside : Step N
  | cohen (q : WithTop N.Height) : Step N
  | second (p : N.Height) : Step N

/-- The position of a step in the order of all steps. -/
def Step.rank {N : IndexData K} : Step N → ℕ ×ₗ WithBot (WithTop N.Height)
  | .line i => toLex (0, i.map (↑))
  | .beside => toLex (1, ⊥)
  | .cohen q => toLex (2, q)
  | .second p => toLex (3, ((p : WithTop N.Height) : WithBot (WithTop N.Height)))

/-- Different steps have different positions. -/
theorem Step.rank_injective {N : IndexData K} : Function.Injective (Step.rank (N := N)) := by
  rintro (i | _ | q | p) (i' | _ | q' | p') h <;> simp [Step.rank] at h ⊢
  · exact WithBot.map_injective WithTop.coe_injective h
  all_goals exact h

/-- The steps are linearly ordered by their positions. -/
instance (N : IndexData K) : LinearOrder (Step N) := LinearOrder.lift' _ Step.rank_injective

variable (N : IndexData K)

/-- The number of coordinates of a Cohen part: ξ_p for the height p, and κ for the additional one.
-/
def size (κ : Cardinal.{u}) : WithTop N.Height → Cardinal.{u}
  | ⊤ => κ
  | (p : N.Height) => (N.prep p).ξ

variable [WellFoundedLT K]

/-- This is a well-ordering. -/
instance : WellFoundedLT (Step N) :=
  (show StrictMono (Step.rank (N := N)) from fun _ _ h ↦ h).wellFoundedLT

variable (P : Type u) [Preorder P] [OrderTop P]

/-- What stands beside the forcing at one index: a name for a partial ordering over P, and one more
Cohen part. The latter adds κ many subsets of the cardinal which is the width at the place `seat`.
-/
structure Surroundings where
  /-- The conditions of the additional partial ordering. -/
  B : Type u
  /-- We read its name over P with the preparations before the smallest place, and there are none.
  -/
  beside : PosetName (N.Before P ⊥) B
  largest : B
  le_largest : ∀ w x, beside.le w x largest
  refines : beside.CanCorrectNames
  seat : N.Place
  κ : Cardinal.{u}
  many : κ = 0 ∨ κ.IsInaccessible ∧ (N.prep seat).ξ ≤ κ

namespace Surroundings
variable {N P} (S : N.Surroundings P)

/-- The place to which the width of a Cohen part belongs. -/
def seatOf : WithTop N.Height → N.Place
  | ⊤ => S.seat
  | (p : N.Height) => N.seat p

/-- The place of a step. In the sense of uniform comparison the step sees only P and the
preparations before this place. -/
def place : N.Step → N.Place
  | .line i => i
  | .beside => ⊥
  | .cohen q => S.seatOf q
  | .second p => p

/-- A Cohen part has no coordinates at all, or inaccessibly many, and then there are at least ξ_j of
them if its width belongs to the place j. -/
theorem many' : ∀ q, N.size S.κ q = 0 ∨
    (N.size S.κ q).IsInaccessible ∧ (N.prep (S.seatOf q)).ξ ≤ N.size S.κ q
  | ⊤ => S.many
  | (p : N.Height) => .inr ⟨(N.prep p).high, ((N.ξ_lt_b (N.seat_lt p)).trans (N.prep p).b_lt).le⟩

end Surroundings

variable {N}

/-! ### What a step sees

We define the conditions of a step, the partial ordering over which it is defined, and the ordering
of its conditions. A condition of the iteration consists of an element w of P and of a function q,
whose value at a step k is a condition of this step. It tells us everything which the step k has to
know.
-/

/-- The Cohen conditions with κ coordinates whose width belongs to the place i. -/
abbrev Cohen (N : IndexData K) (i : N.Place) (κ : Cardinal.{u}) : Type u :=
  CohenCondition (N.width i) (N.Before P i) (Idx κ)

variable {P} (few : #P < (N.prep ⊥).a)

namespace Surroundings
variable (S : N.Surroundings P)

/-- The conditions of the steps. -/
def Values : N.Step → Type u
  | .line i => (N.prep i).forcing.Condition
  | .beside => S.B
  | .cohen q => N.Cohen P (S.seatOf q) (N.size S.κ q)
  | .second p => (N.parameters P few p).SecondCoordinate

/-- What a step sees: P and the preparations before its place, and in the case of the second
coordinate for a height also the Cohen part for this height. -/
def Sees : N.Step → Type u
  | .line i => N.Before P i
  | .beside => N.Before P ⊥
  | .cohen q => N.Before P (S.seatOf q)
  | .second p => (N.parameters P few p).cohen.TwoStep

/-- The orderings of these partial orderings. -/
instance : ∀ k, Preorder (S.Sees few k)
  | .line i => inferInstanceAs (Preorder (N.Before P i))
  | .beside => inferInstanceAs (Preorder (N.Before P ⊥))
  | .cohen q => inferInstanceAs (Preorder (N.Before P (S.seatOf q)))
  | .second p => inferInstanceAs (Preorder (N.parameters P few p).cohen.TwoStep)

/-- The names for the orderings of the steps. -/
def rel : ∀ k, PosetName (S.Sees few k) (S.Values few k)
  | .line i => (N.prep i).name (N.Before P i)
  | .beside => S.beside
  | .cohen q => cohenPoset (N.width (S.seatOf q)) (Projection.refl _) (Idx (N.size S.κ q))
  | .second p => (N.parameters P few p).second

variable {few}

/-- The condition of P with all preparations which is given by w and q. -/
def onLine (w : P) (q : ∀ k, S.Values few k) : N.LineOn P univ :=
  (w, ⟨fun j ↦ q (.line j), trivial, fun _ _ ↦ trivial⟩)

/-- The condition of P with the preparations before i. -/
abbrev before (i : N.Place) (w : P) (q : ∀ k, S.Values few k) : N.Before P i :=
  (S.onLine w q).restrict (Iio i)

variable (few) in
/-- What the step k sees of the condition given by w and q. -/
def see : ∀ k, P → (∀ k, S.Values few k) → S.Sees few k
  | .line i, w, q => S.before i w q
  | .beside, w, q => S.before ⊥ w q
  | .cohen s, w, q => S.before (S.seatOf s) w q
  | .second p, w, q => (S.before p w q, q (.cohen p))

variable {S} {I : Set N.Place} {w w' : P} {q q' : ∀ k, S.Values few k}

/-- What we see of the preparations in I depends only on the values of q at these preparations. -/
theorem onLine_congr (h : ∀ j ∈ I, q (.line j) = q' (.line j)) :
    (S.onLine w q).restrict I = (S.onLine w q').restrict I :=
  On.ext rfl fun j hj ↦
    (restrict_at _ hj).trans ((h j hj).trans (restrict_at (S.onLine w q') hj).symm)

/-- What we see before j determines what we see before i, if i ≤ j. -/
theorem between_before {i j : N.Place} (h : i ≤ j) :
    N.between h (S.before j w q) = S.before i w q :=
  restrict_restrict (Iio_subset_Iio h) _

/-- If i is the place after j, then what we see before i consists of what we see before j and of the
value at the preparation of ξ_j. -/
theorem nextIso_before {j i : N.Place} (next : j ⋖ i) :
    nextIso next (S.before i w q) = (S.before j w q, q (.line j)) :=
  Prod.ext (S.between_before next.le) (UniformIteration.restrict_at _ (mem_Iio.mpr next.lt))

/-- If I is an initial segment, then two conditions of P with the preparations in I are compared as
follows. -/
theorem onLine_le_iff (s : IsLowerSet I) :
    (S.onLine w q).restrict I ≤ (S.onLine w' q').restrict I ↔ w ≤ w' ∧ ∀ j ∈ I,
      ((N.prep j).name (N.Before P j)).le (S.before j w q) (q (.line j)) (q' (.line j)) :=
  restrict_le_restrict (isClosed_line s)

/-- The Cohen part for the height p is compared in the same way whether we regard it as a step or as
a part of the forcing M(β,τ,ξ_p). -/
theorem cohen_le_iff {p : N.Height} {x y} : (N.parameters P few p).cohen.le (S.before p w q) x y ↔
    (cohenPoset (N.width (N.seat p)) (Projection.refl _) (Idx (N.prep p).ξ)).le
      (S.before (N.seat p) w q) x y := by
  rw [← between_before (N.seat_lt p).le]
  rfl

/-- What a step sees depends on the preparations before its place, and in the case of a second
coordinate also on the Cohen part for the same height. -/
theorem see_congr {k : N.Step} (h : ∀ i < S.place k, q (.line i) = q' (.line i))
    (h' : ∀ p, k = .second p → q (.cohen p) = q' (.cohen p)) :
    S.see few k w q = S.see few k w q' :=
  match k with
  | .line _ | .beside | .cohen _ => onLine_congr h
  | .second p => Prod.ext (onLine_congr h) (h' p rfl)

/-- The preparations before the place of a step come before this step. -/
theorem line_lt {i : N.Place} {k : N.Step} (h : i < S.place k) : .line i < k := by
  change Step.rank (.line i) < Step.rank k
  match k with
  | .line j =>
    simp only [Step.rank, Prod.Lex.toLex_lt_toLex, lt_self_iff_false, true_and, false_or]
    exact WithBot.strictMono_map_iff.mpr WithTop.coe_strictMono h
  | .beside => exact (not_lt_bot h).elim
  | .cohen _ => exact Prod.Lex.toLex_lt_toLex.mpr (.inl two_pos)
  | .second _ => exact Prod.Lex.toLex_lt_toLex.mpr (.inl three_pos)

omit [WellFoundedLT K] in
/-- The Cohen part for the height p comes before the second coordinate. -/
theorem cohen_lt_second {p : N.Height} : (.cohen p : N.Step) < .second p :=
  Prod.Lex.toLex_lt_toLex.mpr (.inl (Nat.lt_succ_self 2))

/-- If w extends w', and if q extends q' at all steps before k, then the step k sees a stronger
condition. -/
theorem see_mono {k : N.Step} (l : w ≤ w')
    (h : ∀ i < k, (S.rel few i).le (S.see few i w q) (q i) (q' i)) :
    S.see few k w q ≤ S.see few k w' q' :=
  have before : S.before (S.place k) w q ≤ S.before (S.place k) w' q' :=
    (onLine_le_iff (.Iio _)).mpr ⟨l, fun _ hj ↦ h _ (line_lt hj)⟩
  match k with
  | .line _ | .beside | .cohen _ => before
  | .second _ => ⟨before, (cohen_le_iff (few := few)).mpr (h (.cohen _) cohen_lt_second)⟩

/-- We replace the values of q at the preparations by the values of v. -/
def withLine (v : ∀ j, (N.prep j).forcing.Condition) (q : ∀ k, S.Values few k) :
    ∀ k, S.Values few k
  | .line j => v j
  | .beside => q .beside
  | .cohen s => q (.cohen s)
  | .second p => q (.second p)

/-- Let e extend what we see of the preparations in I. Then we may extend w, and the values of q at
the preparations, such that what we see of the preparations in I extends e. -/
theorem onLine_lift (s : IsLowerSet I) {e : N.LineOn P I} (l : e ≤ (S.onLine w q).restrict I) :
    ∃ w' ≤ w, ∃ v, (∀ j, ((N.prep j).name (N.Before P j)).le (S.before j w' (withLine v q)) (v j)
      (q (.line j))) ∧ (S.onLine w' (withLine v q)).restrict I ≤ e := by
  obtain ⟨z, hz, k⟩ := (part (isClosed_line s) (subset_univ I)).take.lift _ _ l
  obtain ⟨hw, h⟩ := le_iff.mp hz
  exact ⟨z.1, hw, z.2, fun j ↦ h j trivial, k⟩

/-- Let e extend what the step k sees of w and q. Then w and q have extensions such that what the
step sees of them extends e. This is the clause in the definition of an iteration with full support
which connects the partial orderings of the single steps with the whole iteration. -/
theorem see_lift {k : N.Step} {e : S.Sees few k} (l : e ≤ S.see few k w q) :
    ∃ w' ≤ w, ∃ q', (∀ k, (S.rel few k).le (S.see few k w' q') (q' k) (q k)) ∧
      S.see few k w' q' ≤ e := by
  match k with
  | .line _ | .beside | .cohen _ =>
    obtain ⟨w', hw, v, h, k⟩ := onLine_lift (.Iio _) l
    exact ⟨w', hw, withLine v q, fun
      | .line j => h j | .beside | .cohen _ | .second _ => PosetName.refl _ _ _, k⟩
  | .second p =>
    obtain ⟨w', hw, v, h, k⟩ := onLine_lift (.Iio _) l.1
    -- We take the given condition of the Cohen part for p, and we keep the others.
    let q' := Function.update (withLine v q) (.cohen p) e.2
    have at_ : q' (.cohen p) = e.2 := Function.update_self _ _ _
    have off (k) (n : k ≠ .cohen p) : q' k = withLine v q k := Function.update_of_ne n _ _
    have line (i) : S.before i w' q' = S.before i w' (withLine v q) :=
      onLine_congr fun j _ ↦ off (.line j) (by simp)
    have k : S.before p w' q' ≤ e.1 := (line p).trans_le k
    refine ⟨w', hw, q', fun
      | .line j => ?_
      | .beside => PosetName.le_of_eq _ (off .beside (by simp))
      | .second r => PosetName.le_of_eq _ (off (.second r) (by simp))
      | .cohen s => ?_, k, PosetName.le_of_eq _ at_⟩
    · refine (PosetName.le_congr _ (line j)).mpr ?_
      rw [off (.line j) (by simp)]
      exact h j
    by_cases hs : s = p
    · subst hs
      exact (cohen_le_iff (few := few)).mp (PosetName.trans _ (PosetName.le_of_eq _ at_)
        (PosetName.mono _ k l.2))
    exact PosetName.le_of_eq _ (off (.cohen s) (by simpa using hs))

variable (S few)

/-! ### The iteration

We put the steps together. Every step has a largest condition, and names for its conditions can be
corrected. Moreover P with some of the preparations describes these preparations, in the sense of
GlobalIteration/RearrangingTheSteps.
-/

/-- The forcing at one index with its surroundings, as an iteration with full support over P. -/
def iteration : FullSupportIteration P N.Step (S.Values few) where
  F := S.Sees few
  R := S.rel few
  see := S.see few
  loc _ _ _ _ h := see_congr (fun _ hi ↦ h _ (line_lt hi)) fun _ e ↦ h _ (e ▸ cohen_lt_second)
  mono := see_mono
  lift := see_lift

/-- The largest conditions of all steps. -/
def nil : ∀ k, S.Values few k
  | .line i => (N.prep i).forcing.largest
  | .beside => S.largest
  | .cohen q => SmallSupport.empty _ (N.width_reg (S.seatOf q)).pos _
  | .second p => (N.parameters P few p).largestSecond

/-- They are forced to be largest conditions. -/
theorem le_nil : ∀ k e x, (S.rel few k).le e x (S.nil few k)
  | .line i, _, _ => (N.prep i).forcing.le_largest (UniformIteration.root (P := P)) _ _
  | .beside, _, _ => S.le_largest _ _
  | .cohen q, _, _ => PosetName.supportProd_le_empty _ (N.width_reg (S.seatOf q)).pos _ _
  | .second p, _, _ => (N.parameters P few p).second_top _ _

/-- Names can be corrected at every step. -/
theorem canCorrectNames : ∀ k, (S.rel few k).CanCorrectNames
  | .line i => ((N.prep i).name_directedClosed (N.card_before_lt few i)).refines
      (N.prep i).reg.aleph0_le
  | .beside => S.refines
  | .cohen q =>
    (cohenPoset_directedClosed (N.width_reg (S.seatOf q))).refines (N.width_reg _).aleph0_le
  | .second p => (N.parameters P few p).second_refines

/-- The preparations at the places in I. -/
def lines (I : Set N.Place) : Set N.Step := Step.line '' I

/-- P with the preparations at the places in I describes these preparations. -/
def lineDescription (s : IsLowerSet I) :
    (S.iteration few).Description (lines I) (N.LineOn P I) where
  of w q := (S.onLine w q).restrict I
  loc h := onLine_congr fun j hj ↦ h _ ⟨j, hj, rfl⟩
  le_iff := (onLine_le_iff s).trans (and_congr_right'
    ⟨fun h _ ⟨j, hj, e⟩ ↦ e ▸ h j hj, fun h j hj ↦ h _ ⟨j, hj, rfl⟩⟩)
  onto v := ⟨v.1, withLine v.2 (S.nil few), On.ext rfl fun _ hj ↦ restrict_at _ hj⟩

/-! ### Uniform comparison

P with the preparations before the place of a step is an initial part of what this step sees. If the
conditions of the step are compared by means of this part only, then we say that they are compared
uniformly. We show that there are lower bounds for requests which are made by this part, and that
the steps up to a given place are Knaster if they are not preparations.
-/

/-- P with the preparations before its place is an initial part of what a step sees. -/
def part : ∀ k, InitialPart (N.Before P (S.place k)) (S.Sees few k)
  | .line _ | .beside | .cohen _ => InitialPart.refl _
  | .second p => PosetName.embed _ _ (N.parameters P few p).cohen_top

/-- So this is what a step sees in the sense of uniform comparison. -/
theorem part_see : ∀ k w q, (S.part few k).take (S.see few k w q) = S.before (S.place k) w q
  | .line _, _, _ | .beside, _, _ | .cohen _, _, _ | .second _, _, _ => rfl

/-- If j lies before the place of a step, then this step has lower bounds, for fewer than ξ_j
requests which are made by P and the preparations before its place. -/
theorem hasBounds {j : N.Place} : ∀ k, j < S.place k →
    HasLowerBounds (N.prep j).ξ (S.part few k).take (S.rel few k)
  | .line i, h => (((N.prep i).name_directedClosed (N.card_before_lt few i)).hasLowerBounds
      (N.prep i).reg.aleph0_le _).mono (N.ξ_lt_b h).le
  | .beside, h => (not_lt_bot h).elim
  | .cohen _, h =>
    ((cohenPoset_directedClosed (N.width_reg _)).hasLowerBounds (N.width_reg _).aleph0_le _).mono
      (N.ξ_lt_width h).le
  | .second p, h => ((N.parameters P few p).second_hasLowerBounds (Projection.refl _)).mono
      (N.ξ_le_pred h)

/-- If the partial ordering which stands beside the forcing is forced to be <b-directed closed,
where b is the closure of the first preparation, then every step has such lower bounds for fewer
than b requests. -/
theorem hasBounds_first (h : S.beside.IsDirectedClosed (N.prep ⊥).b) : ∀ k,
    HasLowerBounds (N.prep ⊥).b (S.part few k).take (S.rel few k)
  | .line i => (((N.prep i).name_directedClosed (N.card_before_lt few i)).hasLowerBounds
      (N.prep i).reg.aleph0_le _).mono (N.b_mono i)
  | .beside => h.hasLowerBounds (N.prep ⊥).reg.aleph0_le _
  | .cohen _ =>
    ((cohenPoset_directedClosed (N.width_reg _)).hasLowerBounds (N.width_reg _).aleph0_le _).mono
      ((N.b_mono _).trans (N.prep _).lt.le)
  | .second p => ((N.parameters P few p).second_hasLowerBounds (Projection.refl _)).mono
      ((N.prep ⊥).b_lt.le.trans (N.ξ_le_pred (WithBot.bot_lt_coe p)))

include few in
/-- Let the place of a step be at most j, and suppose that the step is not a preparation. Then its
term forcing is ξ_j-Knaster, if this is true at the smallest place for what stands beside the
forcing. -/
theorem isKnasterAt (thin : IsKnasterAt (N.prep ⊥).ξ S.beside.TermForcing) {j : N.Place} :
    ∀ k, S.place k ≤ j → k ∉ lines univ → IsKnasterAt (N.prep j).ξ (S.rel few k).TermForcing
  | .line i, _, h => (h ⟨i, trivial, rfl⟩).elim
  | .beside, _, _ => thin.grows (N.ξ_mono bot_le)
  | .cohen q, h, _ => PosetName.supportProd_isKnasterAt (N.width_reg _).aleph0_le
      ((N.width_lt _).trans_le (N.ξ_mono h)) fun _ ↦ (letters (L := N.Before P (S.seatOf q))
        (N.prep _).high.isStrongLimit ((N.card_before_lt few _).trans (N.prep _).below)).trans_le
          (N.ξ_mono h)
  | .second p, h, _ =>
      let r := N.parameters P few p
      have h' : IsKnasterAt (N.prep p).ξ r.second.TermForcing :=
        PosetName.supportProd_isKnasterAt r.low.aleph0_le r.below fun j ↦ r.card_value_lt j.1
      h'.grows (N.ξ_mono h)

end Surroundings

/-! ### The number of conditions

There are fewer steps than the smallest prepared cardinal has elements. How many conditions are
there at a step? For the height p both the Cohen part and the second coordinate have exactly ξ_p
conditions. These are functions with a small domain on a set of size ξ_p, and there are fewer than
ξ_p names for their values. Note that the number of conditions does not depend on P.
-/

omit [WellFoundedLT K] in
/-- There are few steps. -/
theorem card_step_lt : #N.Step < (N.prep ⊥).a := by
  have big := (N.prep ⊥).base
  have add {c d} := add_lt_of_lt (a := c) (b := d) big.aleph0_lt.le
  let f : N.Step → N.Place ⊕ WithTop N.Place ⊕ N.Place
    | .line i => .inl i
    | .beside => .inr (.inl ⊥)
    | .cohen ⊤ => .inr (.inl ⊤)
    | .cohen (p : N.Height) => .inr (.inl (p : N.Place))
    | .second p => .inr (.inr p)
  have inj : Function.Injective f := by
    rintro (i | _ | (_ | q) | p) (i' | _ | (_ | q') | p') h <;> simp_all [f]
  have place := N.card_place_lt.trans (N.prep ⊥).lt
  refine (mk_le_of_injective inj).trans_lt ?_
  rw [mk_sum, mk_sum, show #(WithTop N.Place) = _ from mk_option]
  simpa using add place (add (add place (one_lt_aleph0.trans big.aleph0_lt)) place)

omit [WellFoundedLT K] in
/-- This is also true with one more step. -/
theorem card_withTop_step_lt : #(WithTop N.Step) < (N.prep ⊥).a :=
  option_small (N.prep ⊥).base.aleph0_lt.le card_step_lt

/-- Let d be inaccessible. If there are d coordinates, and at most d values at each of them, then
there are exactly d partial functions with a small domain. -/
theorem _root_.TreeProperty.card_smallSupport {d δ : Cardinal.{u}} {J : Type u} {A : J → Type u}
    [∀ j, Nonempty (A j)] (high : d.IsInaccessible) (inf : ℵ₀ ≤ δ) (le : δ ≤ d) (hJ : #J = d)
    (hA : ∀ j, #(A j) ≤ d) : #(SmallSupport δ A) = d := by
  -- Different elements of J give different functions which are defined at one coordinate only.
  let e := SmallSupport.empty δ (aleph0_pos.trans_le inf) A
  refine (mk_partial_functions_le high le hJ.le hA).antisymm (hJ.symm.trans_le (mk_le_of_injective
    (f := fun j ↦ PosetName.changeAt inf e j (Classical.arbitrary _)) fun i j h ↦ by_contra
      fun ne ↦ ?_))
  have h := congrArg (fun x : SmallSupport δ A ↦ x.lookup i) h
  exact Option.some_ne_none _ ((PosetName.here inf e i _).symm.trans
    (h.trans (PosetName.away inf e _ ne)))

include few in
/-- Suppose that the number κ of coordinates is inaccessible and at least ξ_i. Then there are
exactly κ Cohen conditions whose width belongs to i. -/
theorem card_cohen {i : N.Place} {κ : Cardinal.{u}} (high : κ.IsInaccessible)
    (le : (N.prep i).ξ ≤ κ) : #(N.Cohen P i κ) = κ :=
  card_smallSupport high (N.width_reg i).aleph0_le ((N.width_lt i).le.trans le) (mk_ord_toType κ)
    fun _ ↦ ((letters (N.prep i).high.isStrongLimit
      ((N.card_before_lt few i).trans (N.prep i).below)).trans_le le).le

include few in
/-- In particular there are exactly ξ_p conditions of the Cohen part for the height p. -/
theorem card_cohen_height (p : N.Height) : #(N.Cohen P (N.seat p) (N.prep p).ξ) = (N.prep p).ξ :=
  card_cohen few (N.prep p).high (N.ξ_mono (N.seat_lt p).le)

/-- If there are no coordinates, then there is one Cohen condition. -/
theorem card_cohen_zero (i : N.Place) : #(N.Cohen P i 0) = 1 :=
  have _ : IsEmpty (Idx 0) := mk_eq_zero_iff.mp (mk_ord_toType 0)
  eq_one_iff_unique.mpr ⟨⟨fun _ _ ↦ LtPartialFunction.ext fun j ↦ isEmptyElim j⟩,
    ⟨SmallSupport.empty _ (N.width_reg i).pos _⟩⟩

/-- There are exactly ξ_p conditions of the second coordinate for the height p. -/
theorem card_second (p : N.Height) :
    #(N.parameters P few p).SecondCoordinate = (N.prep p).ξ := by
  let r := N.parameters P few p
  refine card_smallSupport (N.prep p).high r.low.aleph0_le r.below.le ?_ fun j ↦
    (r.card_value_lt j.1).le
  rw [mk_prod, lift_id, lift_id, mk_ord_toType, mk_ord_toType]
  exact mul_eq_left (N.prep p).high.aleph0_lt.le r.below.le r.low.pos.ne'

/-- Let χ be an inaccessible cardinal which is larger than all prepared cardinals. Then there are
fewer than χ conditions at every step. -/
theorem Surroundings.card_values_lt (S : N.Surroundings P) {χ : Cardinal.{u}}
    (high : χ.IsInaccessible) (below : ∀ j, (N.prep j).ξ < χ) (hB : #S.B < χ) (hκ : S.κ < χ) :
    ∀ k, #(S.Values few k) < χ
  | .line i => (N.prep i).card_forcing_le.trans_lt (below i)
  | .beside => hB
  | .cohen q => by
    have hq : N.size S.κ q < χ := match q with
      | ⊤ => hκ
      | (p : N.Height) => below p
    change #(N.Cohen P (S.seatOf q) (N.size S.κ q)) < χ
    rcases S.many' q with e | ⟨h, le⟩
    · rw [e, card_cohen_zero]
      exact one_lt_aleph0.trans high.aleph0_lt
    exact (card_cohen few h le).trans_lt hq
  | .second p => (card_second few p).trans_lt (below p)

/-! ### One more step

We add one more step to the iteration of all steps. It is defined over the whole iteration. Its
place is ⊤, which comes after all places, and so in the sense of uniform comparison it sees P with
all preparations.
-/

namespace Surroundings
variable (S : N.Surroundings P)

/-- One more step after the forcing at one index and its surroundings: a name for a partial ordering
for which names can be corrected, with some element of it. -/
structure Continuation where
  Z : Type u
  name : PosetName (S.iteration few).toName.TwoStep Z
  default : Z
  refines : name.CanCorrectNames

variable {S few}

namespace Continuation
variable (L : S.Continuation few)

/-- The iteration of all steps, together with the last one. -/
def iteration : FullSupportIteration P (WithTop N.Step) (WithLast (S.Values few) L.Z) :=
  (S.iteration few).snoc L.name

/-- The largest conditions of the steps, and the given element for the last one. -/
def nil : ∀ k, WithLast (S.Values few) L.Z k
  | ⊤ => L.default
  | (k : N.Step) => S.nil few k

/-- Names for conditions can be corrected at every step. -/
theorem canCorrectNames : ∀ k, (L.iteration.R k).CanCorrectNames
  | ⊤ => L.refines
  | (k : N.Step) => S.canCorrectNames few k

/-- The places of the steps. The last step comes after all places. -/
def place (_ : S.Continuation few) : WithTop N.Step → WithTop N.Place := WithTop.map S.place

/-- P with the preparations before its place is an initial part of what a step sees. -/
def part : ∀ k, InitialPart (N.LineOn P (N.below (L.place k))) (L.iteration.F k)
  | ⊤ => (S.lineDescription few isLowerSet_univ).initialPart (S.nil few) (S.le_nil few)
  | (k : N.Step) => S.part few k

/-- What a step sees determines the element of P. -/
theorem root_see : ∀ k w q, UniformIteration.root (P := P) ((L.part k).take
    (L.iteration.see k w q)) = w
  | ⊤, _, _ => rfl
  | (k : N.Step), w, q => congrArg (fun e ↦ UniformIteration.root (P := P) e)
      (S.part_see few k w fun k ↦ q k)

section
variable (cl : S.beside.IsDirectedClosed (N.prep ⊥).b)
    (bd : HasLowerBounds (N.prep ⊥).b (L.part ⊤).take L.name)
include cl bd

/-- Let b be the closure of the first preparation. If the partial ordering beside the forcing at the
index is forced to be <b-directed closed, and if the last step has lower bounds for fewer than b
requests, then every step has such lower bounds for requests over P. -/
theorem hasBounds_first : ∀ k, HasLowerBounds (N.prep ⊥).b
    ((L.part k).take.comp (UniformIteration.root (P := P))) (L.iteration.R k)
  | ⊤ => bd.over _
  | (k : N.Step) => (S.hasBounds_first few cl k).over _

/-- In this case the iteration of all steps is forced to be <b-directed closed. -/
theorem directedClosed : L.iteration.toName.IsDirectedClosed (N.prep ⊥).b :=
  (FullSupportIteration.hasLowerBounds (π := .refl P) L.root_see L.nil
    (L.hasBounds_first cl bd)).bounds L.nil

end

end Continuation

variable (S few)

/-- No step after the forcing at one index and its surroundings. -/
def alone : S.Continuation few where
  Z := PUnit
  name := PosetName.ofGround _ PUnit.{u+1}
  default := ⟨⟩
  refines _ _ y _ := ⟨y, le_rfl, fun _ ↦ le_rfl⟩

/-- The last step does no harm if there is none. -/
theorem alone_hasBounds {κ : Cardinal.{u}} :
    HasLowerBounds κ ((S.alone few).part ⊤).take (S.alone few).name :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ ↦ ⟨⟨⟩, fun _ _ _ _ ↦ le_rfl, fun _ ↦ le_rfl⟩

/-- Nothing stands beside the forcing: the additional partial ordering has one element, and the
additional Cohen part has no coordinates. -/
def none (N : IndexData K) (P : Type u) [Preorder P] [OrderTop P] : N.Surroundings P where
  B := PUnit
  beside := PosetName.ofGround _ PUnit.{u+1}
  largest := ⟨⟩
  le_largest _ _ := le_rfl
  refines _ _ y _ := ⟨y, le_rfl, fun _ ↦ le_rfl⟩
  seat := ⊥
  κ := 0
  many := .inl rfl

end Surroundings

/-! ### The forcing at one index

If nothing stands beside the forcing, and if nothing comes after it, then the iteration of all steps
is the forcing at the index. We want to regard it as a uniform forcing which is defined over every
partial ordering P with sufficiently few elements. For this the conditions have to form a set which
does not depend on P. But there are equally many of them over every P. So the conditions over the
partial ordering with one element can be used as codes for the conditions over P.
-/

variable (N P)

omit [WellFoundedLT K] in
/-- The partial ordering with one element is sufficiently small. -/
theorem onePoint_small : #PUnit.{u+1} < (N.prep ⊥).a :=
  mk_punit.trans_lt (one_lt_aleph0.trans (N.prep ⊥).base.aleph0_lt)

/-- The conditions of the forcing at one index over the partial ordering with one element. -/
abbrev Condition : Type u :=
  ∀ k, WithLast ((Surroundings.none N PUnit).Values N.onePoint_small) PUnit k

/-- The largest one of these conditions. -/
def largest : N.Condition := ((Surroundings.none N PUnit).alone N.onePoint_small).nil

/-- They can be used as codes for the conditions over P, and the largest condition is a code for the
largest condition. -/
theorem exists_decoding : ∃ e : N.Condition ≃ ∀ k, WithLast ((Surroundings.none N P).Values few)
    PUnit k, e N.largest = ((Surroundings.none N P).alone few).nil := by
  have same : ∀ k, #(WithLast ((Surroundings.none N PUnit).Values N.onePoint_small) PUnit k) =
      #(WithLast ((Surroundings.none N P).Values few) PUnit k)
    | ⊤ | (.line _ : N.Step) | (.beside : N.Step) => rfl
    | (.cohen ⊤ : N.Step) => (card_cohen_zero ⊥).trans (card_cohen_zero ⊥).symm
    | (.cohen (p : N.Height) : N.Step) =>
      (card_cohen_height N.onePoint_small p).trans (card_cohen_height few p).symm
    | (.second p : N.Step) => (card_second N.onePoint_small p).trans (card_second few p).symm
  let e := Equiv.piCongrRight fun k ↦ Classical.choice (Cardinal.eq.mp (same k))
  exact ⟨e.trans (Equiv.swap (e N.largest) _), Equiv.swap_apply_left _ _⟩

/-- The condition over P with a given code. -/
def decode : N.Condition ≃ ∀ k, WithLast ((Surroundings.none N P).Values few) PUnit k :=
  (N.exists_decoding P few).choose

/-- The forcing at one index, as a name over P: the iteration of its steps, where nothing stands
beside them and nothing comes after them. The conditions are given by their codes. -/
def name : PosetName P N.Condition :=
  named ((Surroundings.none N P).alone few).iteration.toName (N.decode P few)

/-- So P with the forcing at one index is isomorphic to the iteration of the steps. -/
def nameIso : (N.name P few).TwoStep ≃o
    ((Surroundings.none N P).alone few).iteration.toName.TwoStep where
  toEquiv := (Equiv.refl P).prodCongr (N.decode P few)
  map_rel_iff' := Iff.rfl

/-- The code of the largest condition is forced to be a largest condition. -/
theorem name_le_largest (p : P) (x) : (N.name P few).le p x N.largest := fun k ↦
  (congrFun (N.exists_decoding P few).choose_spec k).symm ▸ match k with
    | ⊤ => le_rfl
    | (k : N.Step) => (Surroundings.none N P).le_nil few k _ _

/-- The forcing at one index is forced to be <b-directed closed, where b is the smallest cardinal
which belongs to the index. -/
theorem name_directedClosed : (N.name P few).IsDirectedClosed (N.prep ⊥).b :=
  named_directedClosed (((Surroundings.none N P).alone few).directedClosed
    (fun _ _ _ _ _ _ ↦ ⟨⟨⟩, fun _ _ _ ↦ le_rfl⟩) ((Surroundings.none N P).alone_hasBounds few))
      (N.decode P few).surjective

/-- The forcing at one index as a uniform forcing. If P has too many elements, then we take a
trivial partial ordering. (This will not occur.) -/
def forcing : UniformForcing.{u} where
  Condition := N.Condition
  rel {P _} _ _ _ _ _ := .provided (#P < (N.prep ⊥).a) (N.name P)
  largest := N.largest
  le_largest _ p x := PosetName.provided_le fun few ↦ N.name_le_largest _ few p x

/-- If P has few elements, then the uniform forcing is what we want it to be. -/
theorem forcing_rel {D : Type u} [Preorder D] [OrderTop D] (π : Projection P D) :
    N.forcing.rel π = N.name P few := PosetName.provided_eq few _

/-- Let c be an inaccessible cardinal which is larger than all prepared cardinals. Then the forcing
at one index has fewer than c conditions. -/
theorem card_forcing_lt {c : Cardinal.{u}} (big : c.IsInaccessible) (h : ∀ j, (N.prep j).ξ < c) :
    #N.forcing.Condition < c :=
  have one : #PUnit.{u+1} < c := mk_punit.trans_lt (one_lt_aleph0.trans big.aleph0_lt)
  mk_pi_lt big (card_withTop_step_lt.trans ((N.prep ⊥).below.trans (h ⊥))) fun
    | ⊤ => one
    | (k : N.Step) =>
      (Surroundings.none N PUnit).card_values_lt N.onePoint_small big h one big.pos k

end PartialMemory.IndexData

end TreeProperty
