module

public import NoAronszajn.LargeCardinals.NormalMeasures
public import NoAronszajn.MitchellForcing.CohenForcing
public import NoAronszajn.PreparedCardinals.Lotteries
public import NoAronszajn.PreparedCardinals.UniformIterations

/-!
# The preparation of a cardinal

Let ξ be an inaccessible cardinal with sufficiently many normal measures. We want to prepare ξ for
everything that is forced later. After the preparation an elementary embedding with critical point ξ
should still lift if we force with a partial ordering which is <ξ-directed closed. For this purpose
we use a lottery preparation, following Hamkins. In the global iteration many cardinals are prepared
in this way. In this chapter we define the preparation of a single cardinal, and we prove its basic
properties. That embeddings lift is shown in PreparedCardinals/LiftingThroughAPreparation.

The preparation depends on two smaller cardinals b < a < ξ, where b is regular and a is
inaccessible. It is defined over a base P with fewer than a elements, and it has two kinds of
places.

* Cohen subsets. For every ordinal i < ξ we add a new element of {0,1}, with conditions of size less
  than b. For the branch lemma of PreparedCardinals/BranchLemma they are arranged as ξ many new
  subsets of b, which choose between conditions.
* The lottery. Its stages are certain inaccessible cardinals c with a < c < ξ. At the stage c the
  generic filter chooses a partial ordering, and we force with it. On offer are all partial
  orderings of a certain set which are forced to be <c-directed closed
  (PreparedCardinals/Lotteries).

This is an iteration of uniform forcings with memories, in the sense of
PreparedCardinals/UniformIterations. The Cohen places remember nothing but P, so that their values
can be prescribed without looking at the choices which are made in the lottery. A stage c remembers
all places which belong to smaller ordinals. The supports are Easton supports: for every regular
cardinal c ≥ b, a support contains fewer than c stages below c and fewer than c Cohen places. In
particular it contains fewer than b Cohen places altogether.

**The idea.** How many conditions are there at a stage c, and which partial orderings do we offer?
It is not enough to offer partial orderings with at most c conditions, since the forcing which comes
later may be much larger than ξ. Here we use a function f on ξ which belongs to the data of the
preparation. In the applications it is a Menas function (LargeCardinals/CardinalsWithMeasures). Its
values are less than ξ, but with respect to suitable measures they are, at almost all points, as
large as we need them. So at the stage c we offer partial orderings of a set of size f(c) + 1. On
the other hand, we take c as a stage only if there are fewer than c conditions at every smaller
stage. Then at most 2^c conditions belong to ordinals below c, and this gives us a bound for the
number of conditions at the stage c.

The chain condition is the usual one for Easton supports. Let U be a normal measure on ξ, and let ξ
many conditions p(y) be given, for y < ξ. For almost every ordinal y the part of p(y) below y is
bounded below y, since y is inaccessible. By normality it is the same condition q for almost every
y. Now we take two such ordinals y < y', where y' lies above the support of p(y). Then p(y) and
p(y') agree wherever both of them are not trivial, and so they are compatible.

## Main definitions

* `PartialMemory.Preparation`: the cardinals b < a < ξ and the function f on which the preparation
  depends.
* `PartialMemory.Preparation.IsStage`, `PartialMemory.Preparation.Place`: the stages of the lottery,
  and the places of the iteration.
* `PartialMemory.Preparation.iteration`: the preparation as an iteration of uniform forcings.
* `PartialMemory.Preparation.name`, `PartialMemory.Preparation.forcing`: the preparation as a name
  over P, and as a uniform forcing. In the second form it becomes one step of the forcing at an
  index.
* `PartialMemory.Preparation.StageTerms`, `PartialMemory.Preparation.CohenPartOver`: the lottery,
  compared at all conditions, and P with the Cohen subsets.
* `PartialMemory.Preparation.cohenPart`: the Cohen conditions which are contained in a condition.

## Main results

* `PartialMemory.Preparation.name_directedClosed`: the preparation is forced to be <b-directed
  closed.
* `PartialMemory.Preparation.cover`: P with the preparation is covered by a product, whose first
  factor is <a-closed (`PartialMemory.Preparation.stageTerms_isLtClosed`), and whose second factor
  has the a-c.c. (`PartialMemory.Preparation.cohenPartOver_chainCondition`).
* `PartialMemory.Preparation.conditions_normal`: a normal measure on ξ is fine and normal for the
  conditions which belong to ordinals below its points.
* `PartialMemory.Preparation.chainCondition`: the ξ-chain condition, if ξ is measurable.
* `PartialMemory.Preparation.card_forcing_le`: there are at most ξ conditions.
-/

@[expose] public section

open Cardinal Set TauCeti.Forcing
open scoped Classical
universe u
noncomputable section

namespace TreeProperty.PartialMemory
open Posets Iterations CohenByNames UniformIteration

/-! ### The definition

We define the stages, the places with their memories and their weights, and the forcing at each
place. The conditions have to form a set of the ground model which does not depend on P. So they are
codes for names, and over every P with fewer than a elements we choose a function which sends the
codes to the names. If P is too large, or if there are too many conditions below a stage, then we
take a trivial partial ordering. (This will not occur.)
-/

/-- The cardinals on which the preparation of an inaccessible cardinal ξ depends. -/
structure Preparation where
  /-- The Cohen subsets are subsets of b, and the preparation is <b-directed closed. -/
  b : Cardinal.{u}
  /-- The preparation is defined over all partial orderings with fewer than a elements, and its
  stages are larger than a. -/
  a : Cardinal.{u}
  /-- The cardinal which is prepared. -/
  ξ : Cardinal.{u}
  reg : b.IsRegular
  lt : b < a
  base : a.IsInaccessible
  below : a < ξ
  high : ξ.IsInaccessible
  /-- This function tells us how large the partial orderings are which are offered at the stages. -/
  f : SizeFunction ξ

namespace Preparation
variable (N : Preparation.{u})

/-- The cardinal b is smaller than ξ. -/
theorem b_lt : N.b < N.ξ := N.lt.trans N.below

/-- At the stage c partial orderings of this set are offered. It has f(c) + 1 elements. -/
abbrev Offered (c : Idx N.ξ) : Type u := Option (Idx (N.f.bound c))

/-- The number of codes for the conditions at the stage c. -/
def codes (c : Idx N.ξ) : Cardinal.{u} := lotteryCodes #(Iio c) #(N.Offered c)

/-- Say that the ordinal c < ξ is a stage if and only if c is an inaccessible cardinal larger than
a, and there are fewer than c codes at every smaller ordinal. -/
structure IsStage (c : Idx N.ξ) : Prop where
  inaccessible : (#(Iio c)).IsInaccessible
  lt : N.a < #(Iio c)
  /-- This says that the ordinal c is a cardinal. -/
  card_lt : ∀ {d}, d < c → #(Iio d) < #(Iio c)
  codes_lt : ∀ {d}, d < c → N.codes d < #(Iio c)

/-- The places of the preparation: the places of the Cohen subsets, one for every ordinal i < ξ, and
the stages of the lottery. -/
inductive Place : Type u
  | cohen (i : Idx N.ξ) : Place
  | stage (c : Idx N.ξ) (h : N.IsStage c) : Place

variable {N}

/-- The ordinal to which a place belongs. -/
def Place.ordinal : N.Place → Idx N.ξ
  | .cohen i => i
  | .stage c _ => c

/-- The memory of a place. The Cohen subsets are defined over the base, and a stage c remembers all
places which belong to smaller ordinals. -/
def Place.memory : N.Place → Set N.Place
  | .cohen _ => ∅
  | .stage c _ => {x | x.ordinal < c}

/-- The weights for the Easton supports. The Cohen places have the weight 0, since a support may
contain fewer than b of them, wherever they are. -/
def Place.weight : N.Place → Cardinal.{u}
  | .cohen _ => 0
  | .stage c _ => #(Iio c)

variable {P : Type u} [Preorder P] (few : #P < N.a)

include few in
/-- If P has fewer than a elements, then all P-names for 0 or 1 can be coded by the ordinals less
than a. -/
theorem exists_bitCode : ∃ f : Idx N.a → BitName P, Function.Surjective f :=
  exists_code (letters N.base.isStrongLimit few).le

/-- The P-names for 0 or 1, given by codes and compared by equality, with a largest element. -/
def bits : PosetName P (Option (Idx N.a)) :=
  withGreatest (named (bitPoset P) (exists_bitCode few).choose)

/-- The forcing at a place: a P-name for 0 or 1, or the lottery of the stage c. -/
def Place.value : N.Place → UniformForcing.{u}
  | .cohen _ => {
    Condition := Option (Idx N.a)
    rel {_ P} _ _ _ _ π := .provided (#P < N.a) fun few ↦ (bits few).pull π
    largest := none
    le_largest _ _ _ := PosetName.provided_le fun _ ↦ trivial }
  | .stage c _ => {
    Condition := Option (Idx (N.codes c))
    rel {D _} _ _ _ _ _ := .provided (#D ≤ 2 ^ #(Iio c)) (fullLottery (N.Offered c))
    largest := none
    le_largest _ _ _ := PosetName.provided_le fun _ ↦ trivial }

variable (N)

/-- The preparation. For every regular cardinal c ≥ b a support contains fewer than c places whose
weight is less than c. -/
def iteration : UniformIteration N.Place :=
  .easton (t := Place.weight) (E := {c | c.IsRegular ∧ N.b ≤ c}) (fun _ h ↦ h.1) Place.value
    Place.memory (Subrelation.wf (r := fun x y ↦ x.ordinal < y.ordinal)
      (fun {x y} h ↦ by cases y; exacts [h.elim, h]) (InvImage.wf Place.ordinal wellFounded_lt)) (by
    rintro (_ | ⟨c, _⟩) (_ | ⟨d, _⟩) h
    · exact h.elim
    · exact h.elim
    · exact empty_subset _
    exact fun x (l : x.ordinal < d) ↦ l.trans h)

/-- Let fewer than κ supports be given, and suppose that κ ≤ c for every regular cardinal c ≥ b
which is larger than the weight of one of their members. Then their union is a support. -/
theorem isSupport_iUnion {κ : Cardinal.{u}} {J : Type u} (small : #J < κ) {s : J → Set N.Place}
    (ok : ∀ j, N.iteration.IsSupport (s j)) (h : ∀ c, c.IsRegular → N.b ≤ c → ∀ j, ∀ x ∈ s j,
      x.weight < c → κ ≤ c) : N.iteration.IsSupport (⋃ j, s j) :=
  IsEastonSupport.iUnion (E := {c | c.IsRegular ∧ N.b ≤ c}) (fun _ h ↦ h.1) small ok
    fun j x hx c hc ↦ h c hc.1 hc.2 j x hx

/-- The preparation as a uniform forcing. -/
def forcing : UniformForcing.{u} where
  Condition := N.iteration.Values univ
  rel {D _} _ _ _ _ _ := N.iteration.name D univ
  largest := N.iteration.nil univ
  le_largest {D _} _ _ _ _ _ _ x := tail_le_nil (P := D) isClosed_empty _ x

variable (P) in
/-- The preparation as a name over P. -/
abbrev name [OrderTop P] : PosetName P N.forcing.Condition := N.iteration.name P univ

/-! ### Counting conditions

We count the conditions which belong to smaller ordinals. There are fewer than ξ of them for every
ordinal less than ξ, and at most 2^c of them for every stage c. So the lottery at a stage c is
indeed defined over everything that the stage remembers.
-/

variable {N}

/-- If S is a set of ordinals less than ξ, then at most |S| + |S| places belong to ordinals in S. -/
theorem card_places_le (S : Set (Idx N.ξ)) : #{x : N.Place // x.ordinal ∈ S} ≤ #S + #S := by
  let f : {x : N.Place // x.ordinal ∈ S} → S ⊕ S
    | ⟨.cohen i, h⟩ => .inl ⟨i, h⟩
    | ⟨.stage c _, h⟩ => .inr ⟨c, h⟩
  refine (mk_le_of_injective (f := f) ?_).trans_eq (by rw [mk_sum]; simp only [lift_id])
  rintro ⟨i | ⟨c, _⟩, _⟩ ⟨j | ⟨d, _⟩, _⟩ e <;> cases e <;> rfl

/-- The set on which the partial orderings offered at the stage c are defined has fewer than ξ
elements. -/
theorem offered_lt (c : Idx N.ξ) : #(N.Offered c) < N.ξ := card_codes_lt N.high (N.f.lt _)

/-- There are fewer than ξ conditions at every place. -/
theorem card_value_lt : ∀ x : N.Place, #x.value.Condition < N.ξ
  | .cohen _ => card_codes_lt N.high N.below
  | .stage c _ =>
    card_codes_lt N.high (lotteryCodes_lt N.high (mk_predecessors_lt _ c) (offered_lt c))

/-- If c is a stage, then there are fewer than c conditions at every place which belongs to a
smaller ordinal. -/
theorem IsStage.card_value_lt {c : Idx N.ξ} (h : N.IsStage c) :
    ∀ x : N.Place, x.ordinal < c → #x.value.Condition < #(Iio c)
  | .cohen _, _ => card_codes_lt h.inaccessible h.lt
  | .stage _ _, l => card_codes_lt h.inaccessible (h.codes_lt l)

omit [Preorder P] in
include few in
/-- What a stage c remembers has at most 2^c conditions. -/
theorem IsStage.card_memory_le {c : Idx N.ξ} (h : N.IsStage c) :
    #(N.iteration.On P (N.iteration.memory (.stage c h))) ≤ 2 ^ #(Iio c) := by
  have inf := h.inaccessible.aleph0_lt.le
  exact N.iteration.card_on_le inf (few.trans h.lt).le ((card_places_le (Iio c)).trans
    (add_le_of_le inf le_rfl le_rfl)) fun x hx ↦ (h.card_value_lt x hx).le

variable (N) in
/-- The places which belong to ordinals less than y. -/
def before (y : Idx N.ξ) : Set N.Place := {x | x.ordinal < y}

/-- This set is closed. -/
theorem isClosed_before (y : Idx N.ξ) : N.iteration.IsClosed (N.before y)
  | .cohen _, _ => empty_subset _
  | .stage _ _, h => fun x (l : x.ordinal < _) ↦ l.trans h

/-- It has fewer than ξ elements. -/
theorem card_before_lt (y : Idx N.ξ) : #(N.before y) < N.ξ := (card_places_le (Iio y)).trans_lt
  (add_lt_of_lt N.high.aleph0_lt.le (mk_predecessors_lt _ y) (mk_predecessors_lt _ y))

/-- The weight of a place is less than ξ. -/
theorem weight_lt : ∀ x : N.Place, x.weight < N.ξ
  | .cohen _ => N.high.pos
  | .stage c _ => mk_predecessors_lt _ c

omit [Preorder P] in
/-- The support of a condition is contained in one of these sets. -/
theorem exists_before (p : N.iteration.On P univ) :
    ∃ y, ∀ x ∉ N.before y, p.2 x = (N.iteration.Q x).largest := by
  have few : #{x // x ∈ {x | p.2 x ≠ (N.iteration.Q x).largest} ∧ x.weight < N.ξ} < N.ξ :=
    p.2.property.1 _ ⟨N.high.isRegular, N.b_lt.le⟩
  obtain ⟨y, hy⟩ := exists_strict_bound N.high.isRegular few fun x ↦ x.val.ordinal
  exact ⟨y, fun x hx ↦ by_contra fun n ↦ hx (hy ⟨x, n, weight_lt x⟩)⟩

variable (N) in
/-- The preparation has at most ξ conditions. -/
theorem card_forcing_le : #N.forcing.Condition ≤ N.ξ := by
  have inf := N.high.aleph0_lt.le
  -- The support of a condition is contained in some set `before y`, and there are fewer than ξ
  -- conditions with support in this set.
  let g (e : Σ y : Idx N.ξ, N.iteration.On PUnit.{u+1} (N.before y)) : N.forcing.Condition :=
    (e.2.restrict univ).2
  have on : Function.Surjective g := fun v ↦ by
    obtain ⟨y, hy⟩ := exists_before (N := N) ((PUnit.unit, v) : N.iteration.On PUnit univ)
    exact ⟨⟨y, _⟩, congrArg (fun p ↦ p.2) ((restrict_restrict_eq_iff (subset_univ _)).mpr hy)⟩
  refine (mk_le_of_surjective on).trans ?_
  rw [mk_sigma]
  refine (sum_le_mk_mul_iSup _).trans (mul_le_of_le inf (mk_ord_toType _).le (ciSup_le' fun y ↦ ?_))
  exact (N.iteration.card_on_lt N.high (mk_punit.trans_lt (one_lt_aleph0.trans N.high.aleph0_lt))
    (card_before_lt y) fun x _ ↦ card_value_lt x).le

/-! ### Closure

The lottery at a stage c is <c-directed closed. Two P-names for 0 or 1 are comparable only if they
are forced to be equal, and so the Cohen places are directed closed for families of any size. The
preparation as a whole is <b-directed closed, since unions of fewer than b supports are supports.
-/

variable [OrderTop P]

/-- The forcing at a stage. -/
theorem iterand_stage {c : Idx N.ξ} (h : N.IsStage c) : N.iteration.iterand P (.stage c h) =
    fullLottery (N.Offered c) (h.card_memory_le few) := PosetName.provided_eq _ _

include few in
/-- The stage c is forced to be <c-directed closed. -/
theorem stage_directedClosed {c : Idx N.ξ} (h : N.IsStage c) :
    (N.iteration.iterand P (.stage c h)).IsDirectedClosed #(Iio c) :=
  iterand_stage few h ▸ fullLottery_directedClosed _

/-- The forcing at a Cohen place. -/
theorem iterand_cohen (i : Idx N.ξ) : N.iteration.iterand P (.cohen i) = (bits few).pull root :=
  PosetName.provided_eq few _

include few in
/-- The Cohen places are forced to be directed closed for families of any size. -/
theorem cohen_directedClosed (i : Idx N.ξ) (κ : Cardinal.{u}) :
    (N.iteration.iterand P (.cohen i)).IsDirectedClosed κ := by
  rw [iterand_cohen few]
  -- The place remembers nothing. So the conditions below it are the elements of P.
  let s := UniformIteration.base (T := N.iteration) (P := P) (N.iteration.memory (.cohen i))
  have e (d) : s.put (root d) = d := On.ext rfl fun _ h ↦ h.elim
  intro J small f U m act
  obtain ⟨w, hw⟩ := withGreatest_directedClosed
    (named_directedClosed (bitPoset_directedClosed (P := P) κ)
    (exists_bitCode few).choose_spec) J small f (fun j p ↦ U j (s.put p))
    (fun j _ _ l h ↦ m j (s.mono l) h) fun p i j hi hj ↦
      have ⟨d, l, k, h, a⟩ := act _ i j hi hj
      ⟨root d, root.mono l, k, (e d).symm ▸ h, a⟩
  exact ⟨w, fun j d h ↦ hw j (root d) ((e d).symm ▸ h)⟩

include few in
/-- Every place is forced to be <b-directed closed. -/
theorem iterand_directedClosed : ∀ x, (N.iteration.iterand P x).IsDirectedClosed N.b
  | .cohen i => cohen_directedClosed few i _
  | .stage _ h => (stage_directedClosed few h).mono (N.lt.trans h.lt).le

variable (N) in
include few in
/-- The preparation is forced to be <b-directed closed. -/
theorem name_directedClosed : (N.name P).IsDirectedClosed N.b :=
  (tail_directedClosed isClosed_empty (fun _ _ ↦ empty_subset _)
    (fun x _ ↦ iterand_directedClosed few x) fun _ small _ ok _ ↦
      N.isSupport_iUnion small ok fun _ _ h _ _ _ _ ↦ h).initial _

/-! ### A cover

As a whole, the preparation is only <b-directed closed. But if we compare the conditions of the
lottery at all conditions of P and of the Cohen part, then we get a partial ordering which is
<a-closed, and P with the preparation is covered by the product of this partial ordering with P and
the Cohen subsets. Why is it <a-closed? The comparison at all Cohen conditions is the comparison at
the trivial one. So it is the comparison over P alone, and there the lottery is directed closed,
stage by stage.
-/

variable (N) in
/-- The places of the Cohen subsets. -/
def cohenSet : Set N.Place := range .cohen

/-- This set is closed, since the Cohen places remember nothing. -/
theorem isClosed_cohenSet : N.iteration.IsClosed N.cohenSet := by
  rintro _ ⟨i, rfl⟩ _ h
  exact h.elim

variable (N P) in
/-- P with the Cohen subsets. -/
abbrev CohenPartOver : Type u := N.iteration.On P N.cohenSet

variable (N P) in
/-- The stages of the lottery, compared at all conditions of P and of the Cohen part. -/
abbrev StageTerms : Type u :=
  (N.iteration.tail (P := P) (univ \ N.cohenSet) isClosed_cohenSet).TermForcing

variable (N) in
include few in
/-- The partial ordering `StageTerms` is <a-closed. -/
theorem stageTerms_isLtClosed : IsLtClosed N.a (N.StageTerms P) := by
  have key (x y : N.StageTerms P) : x ≤ y ↔ (N.iteration.tail (P := P) (univ \ N.cohenSet)
      isClosed_empty).ForcedByAll x.val y.val := by
    have iff {p : N.iteration.On P ∅} := tail_restrict_iff isClosed_empty
      (isClosed_cohenSet (N := N)) (empty_subset _) disjoint_sdiff_left (p := p) (x := x.val)
        (y := y.val)
    refine ⟨fun h p ↦ iff.mp (h _), fun h p ↦ ?_⟩
    have := tail_restrict_mono isClosed_empty (isClosed_cohenSet (N := N)) (empty_subset _)
      disjoint_sdiff_left (h (p.restrict ∅))
    rwa [restrict_self] at this
  have closed : (N.iteration.tail (P := P) (univ \ N.cohenSet) isClosed_empty).IsDirectedClosed
      N.a := by
    refine tail_directedClosed isClosed_empty (fun _ _ ↦ empty_subset _) (fun x hx ↦ ?_)
      fun _ small _ ok sub ↦ N.isSupport_iUnion small ok fun c _ _ j x hx l ↦ ?_
    · cases x with
      | cohen i => exact (hx.2 ⟨i, rfl⟩).elim
      | stage c h => exact (stage_directedClosed few h).mono h.lt.le
    cases x with
    | cohen i => exact ((sub j hx).2 ⟨i, rfl⟩).elim
    | stage d h => exact h.lt.le.trans (le_of_lt l)
  refine BV.closed_of_directed fun I _ small f dir ↦ ?_
  obtain ⟨w, hw⟩ := closed.fixed I small (fun i ↦ ⟨(f i).val⟩) fun i j ↦
    (dir i j).imp fun k h ↦ ⟨(key _ _).mp h.1, (key _ _).mp h.2⟩
  exact ⟨⟨w.val⟩, fun i ↦ (key _ _).mpr (hw i)⟩

variable (N) in
/-- P with the preparation is covered by the product of `StageTerms`, which is <a-closed, with P and
the Cohen subsets. -/
def cover : CoveredIteration (N.StageTerms P) (N.CohenPartOver P) (N.name P).TwoStep :=
  let Z := UniformIteration.cover (P := P) (isClosed_cohenSet (N := N)) (subset_univ _)
    (tail_canCorrectNames _ fun x _ ↦ (iterand_directedClosed few x).refines N.reg.aleph0_le)
  { onto := Z.onto.comp (projectionOfIso nameIso)
    dense := Z.dense.comp (iso_onto _)
    restrict := (projectionOfIso nameIso.symm).comp Z.restrict
    exactLow := Z.exactLow }

/-! ### The Cohen subsets

A condition says something about fewer than b of the Cohen places, and there it contains codes for
P-names for 0 or 1. If we replace the codes by the names, then we get a condition of the partial
ordering `cohenPoset` from MitchellForcing/CohenForcing. Nothing is lost by this, and every such
condition occurs. So the Δ-system argument for Cohen forcing gives us the a-chain condition for P
with the Cohen subsets.
-/

omit [OrderTop P]

/-- The name for 0 or 1 which belongs to a code. If there is no code, then there is no name. -/
def bitName : Option (Idx N.a) → Option (BitName P) := Option.map (exists_bitCode few).choose

/-- The conditions at a Cohen place are compared by means of the names which belong to their codes.
-/
theorem bits_le_iff {e : P} {x y : Option (Idx N.a)} : (bits few).le e x y ↔
    ∀ n, bitName few y = some n → ∃ m, bitName few x = some m ∧ (bitPoset P).le e m n := by
  rcases x with _ | x <;> rcases y with _ | y
  · exact iff_of_true trivial fun _ h ↦ nomatch h
  · exact iff_of_false id fun h ↦ have ⟨_, e, _⟩ := h _ rfl; nomatch e
  · exact iff_of_true trivial fun _ h ↦ nomatch h
  refine ⟨fun h n e ↦ ⟨_, rfl, Option.some.inj e ▸ h⟩, fun h ↦ ?_⟩
  obtain ⟨_, ⟨⟩, h⟩ := h _ rfl
  exact h

/-- Every name for 0 or 1 has a code. -/
theorem bitName_surjective : Function.Surjective (bitName few)
  | none => ⟨none, rfl⟩
  | some n => ((exists_bitCode few).choose_spec n).imp' some fun _ ↦ congrArg some

/-- The Cohen conditions which are contained in p, with the names in place of the codes. -/
def cohenPart {B : Set N.Place} (p : N.iteration.On P B) :
    CohenTwoStep N.b (Projection.refl P) (Idx N.ξ) :=
  (p.1, ⟨fun i ↦ bitName few (p.2 (.cohen i)), by
    refine (mk_le_of_injective (f := fun i ↦ (⟨.cohen i.val, fun n ↦ ?_, N.reg.pos⟩ :
      {x // x ∈ {x | p.2 x ≠ (N.iteration.Q x).largest} ∧ x.weight < N.b})) fun i j e ↦ ?_).trans_lt
        (p.2.property.1 N.b ⟨N.reg, le_rfl⟩)
    · have h := i.property
      rw [mem_ofPred_eq, show p.2 (.cohen i.val) = none from n] at h
      exact Bool.false_ne_true h
    · exact Subtype.ext (Place.cohen.inj (congrArg (fun x ↦ x.val) e))⟩)

variable [OrderTop P]

/-- The Cohen part of p extends the Cohen part of q if and only if this is true for the restrictions
of p and q to the Cohen places. -/
theorem cohenPart_le_iff {B : Set N.Place} {p q : N.iteration.On P B} :
    cohenPart few p ≤ cohenPart few q ↔ p.restrict N.cohenSet ≤ q.restrict N.cohenSet := by
  refine Iff.trans (and_congr_right fun _ ↦ ?_) (restrict_le_restrict isClosed_cohenSet).symm
  refine Iff.trans ?_ forall_mem_range.symm
  exact forall_congr' fun i ↦ (bits_le_iff few).symm.trans
    (by rw [iterand_cohen few]; exact Iff.rfl)

/-- The Cohen part of a condition can be extended arbitrarily, where nothing else is changed. -/
theorem exists_cohenPart_eq (p : N.iteration.On P univ) {v} (h : v ≤ cohenPart few p) :
    ∃ q ≤ p, cohenPart few q = v ∧ ∀ x ∉ N.cohenSet, q.2 x = p.2 x := by
  choose g hg using bitName_surjective few
  have g_none : g none = none := Option.map_eq_none_iff.mp (hg none)
  -- We put codes for the names in v at the Cohen places.
  let w : ∀ x, (N.iteration.Q x).Condition
    | .cohen i => g (v.2.lookup i)
    | .stage _ _ => none
  have sub : {x | w x ≠ (N.iteration.Q x).largest} ⊆ Place.cohen '' v.2.dom := by
    rintro (i | _) n
    · refine ⟨i, by_contra fun k ↦ n ?_, rfl⟩
      exact (congrArg g (LtPartialFunction.lookup_eq_none_iff (p := v.2).mpr k)).trans g_none
    exact (n rfl).elim
  let c : N.iteration.Values N.cohenSet :=
    ⟨w, fun e he ↦ (mk_subtype_mono fun x n ↦ sub n.1).trans_lt
      (mk_image_le.trans_lt (v.2.mk_dom_lt.trans_le he.2)),
      fun x n ↦ image_subset_range _ _ (sub n)⟩
  let q := On.join (show N.iteration.On P N.cohenSet from (v.1, c)) p.2
  have hc (i) : bitName few (q.2 (.cohen i)) = v.2.lookup i :=
    (congrArg (bitName few) (join_in (mem_range_self i))).trans (hg _)
  refine ⟨q, le_iff.mpr ⟨h.1, fun x _ ↦ ?_⟩,
    Prod.ext rfl (LtPartialFunction.ext hc), fun x hx ↦ join_out hx⟩
  by_cases hx : x ∈ N.cohenSet
  · obtain ⟨i, rfl⟩ := hx
    rw [iterand_cohen few]
    exact (bits_le_iff few).mpr ((hc i).symm ▸ h.2 i)
  rw [show q.2 x = p.2 x from join_out hx]
  exact (N.iteration.iterand P x).refl _ _

/-- Every Cohen condition occurs. -/
theorem cohenPart_surjective : Function.Surjective (cohenPart (B := N.cohenSet) few) := fun v ↦ by
  obtain ⟨q, _, h, _⟩ := exists_cohenPart_eq few ⊤ (v := v)
    ⟨le_top, fun i _ h ↦ nomatch (show bitName few none = some _ from h)⟩
  exact ⟨q.restrict _, h ▸ Prod.ext rfl (LtPartialFunction.ext fun i ↦
    congrArg (bitName few) (restrict_at q (mem_range_self i)))⟩

variable (N) in
include few in
/-- P with the Cohen subsets has the a-chain condition. -/
theorem cohenPartOver_chainCondition : ChainCondition N.a (N.CohenPartOver P) := fun I f ac ↦
  (thin N.reg.aleph0_le N.lt (.small (one_lt_aleph0.trans N.base.aleph0_lt) few)
    (letters N.base.isStrongLimit few)).cc N.base I (fun i ↦ cohenPart few (f i))
    fun i j ne ⟨v, h, k⟩ ↦ by
      obtain ⟨q, rfl⟩ := cohenPart_surjective few v
      have h := (cohenPart_le_iff few).mp h
      have k := (cohenPart_le_iff few).mp k
      rw [restrict_self, restrict_self] at h k
      exact ac i j ne ⟨q, h, k⟩

/-! ### The chain condition

Now let a normal measure on ξ be given, where ξ is represented by the function a. We follow the
argument which has been described in the introduction. The first theorem contains the part which
concerns a single condition. It will be used again when we lift an embedding.
-/

section
variable {Z : Type u} {U : Measure N.ξ Z} {a : Z → Idx N.ξ}
    (points : IsNormalFineFor U fun z ↦ Iio (a z))

omit [Preorder P] [OrderTop P] in
include few points in
/-- Let the measure be fine and normal for the ordinals below a(z). Then it is fine and normal for
the conditions which are trivial at all places which belong to a(z) or to larger ordinals. -/
theorem conditions_normal : IsNormalFineFor U fun z ↦
    {p : N.iteration.On P univ | ∀ x ∉ N.before (a z), p.2 x = (N.iteration.Q x).largest} := by
  refine ⟨fun p ↦ ?_, fun R h ↦ ?_⟩
  · obtain ⟨y, hy⟩ := exists_before p
    exact (points.fine y).mono fun z l x hx ↦ hy x fun h ↦
      hx (lt_trans (show x.ordinal < y from h) l)
  -- Claim. If p is trivial beyond a(z), then it is already trivial beyond some y < a(z). For a(z)
  -- is an inaccessible cardinal, and p has an Easton support.
  obtain ⟨w, hw⟩ := exists_le_card_Iio N.b_lt
  have h : ∀ᶠ z in U, ∃ y < a z, ∃ p : N.iteration.On P univ,
      (∀ x ∉ N.before y, p.2 x = (N.iteration.Q x).largest) ∧ R p z := by
    filter_upwards [h, points.isInaccessible N.high, points.fine w] with z ⟨p, hp, r⟩ ⟨i, card⟩ l
    have hp (x) (n : p.2 x ≠ (N.iteration.Q x).largest) : x.ordinal < a z := by_contra (n ∘ hp x)
    have few : #{x // x ∈ {x | p.2 x ≠ (N.iteration.Q x).largest} ∧ x.weight < #(Iio (a z))} <
        #(Iio (a z)) := p.2.property.1 _ ⟨i.isRegular, hw.trans (card w l).le⟩
    have nc : ¬IsCofinal (range fun x : {x // x ∈ {x | p.2 x ≠ (N.iteration.Q x).largest} ∧
        x.weight < #(Iio (a z))} ↦ (⟨x.val.ordinal, hp _ x.property.1⟩ : Iio (a z))) := fun co ↦
      ((Order.cof_le co).trans_lt (mk_range_le.trans_lt few)).not_ge
        (i.le_cof_ord.trans_eq (cof_Iio_of_card_lt card).symm)
    obtain ⟨y, hy⟩ := not_isCofinal_iff.mp nc
    refine ⟨y.val, y.property, p, fun x hx ↦ by_contra fun n ↦ hx (hy _ ⟨⟨x, n, ?_⟩, rfl⟩), r⟩
    cases x with
    | cohen _ => exact i.pos
    | stage c _ => exact card c (hp _ n)
  -- By normality y is constant, and then there are fewer than ξ possibilities for p.
  obtain ⟨y, h⟩ := points.press _ h
  have count : #{p : N.iteration.On P univ //
      ∀ x ∉ N.before y, p.2 x = (N.iteration.Q x).largest} < N.ξ := by
    refine (mk_le_of_injective (f := fun p ↦ p.val.restrict (N.before y))
      fun p q e ↦ ?_).trans_lt (N.iteration.card_on_lt N.high (few.trans N.below)
        (card_before_lt y) fun x _ ↦ card_value_lt x)
    have h (p : {p : N.iteration.On P univ // ∀ x ∉ N.before y, p.2 x =
      (N.iteration.Q x).largest}) := (restrict_restrict_eq_iff (subset_univ _)).mpr p.property
    exact Subtype.ext ((h p).symm.trans ((congrArg (·.restrict univ) e).trans (h q)))
  obtain ⟨p, h⟩ := U.select count (A := fun p ↦ R p.val)
    (h.mono fun z ⟨p, hp, r⟩ ↦ ⟨⟨p, hp⟩, r⟩)
  exact ⟨p.val, h⟩

end

variable (N) in
include few in
/-- Let ξ be measurable. Then P with the preparation has the ξ-chain condition. -/
theorem chainCondition (m : IsMeasurable N.ξ) : ChainCondition N.ξ (N.name P).TwoStep := by
  obtain ⟨-, Z, U, a, points⟩ := m
  refine (iso_onto nameIso).cc fun I (f : I → N.iteration.On P univ) ac ↦ ?_
  by_contra! many
  obtain ⟨g⟩ := (Cardinal.le_def _ _).mp ((mk_ord_toType N.ξ).trans_le many)
  let p (y : Idx N.ξ) := f (g y)
  have normal := conditions_normal (P := P) few points
  -- By normality the part of p(a(z)) at the places before a(z) is the same condition q for almost
  -- every z.
  obtain ⟨q, hq⟩ := normal.press (fun q z ↦
    ((p (a z)).restrict (N.before (a z))).restrict univ = q) (.of_forall fun z ↦
      ⟨_, (restrict_restrict_eq_iff (subset_univ _)).mp
        (congrArg (fun q : N.iteration.On P (N.before (a z)) ↦ q.restrict univ)
          ((restrict_restrict (subset_univ _) _).trans (restrict_self _))), rfl⟩)
  -- We take two such points, where the second one is beyond the support of the first condition.
  obtain ⟨z, hz⟩ := hq.exists
  obtain ⟨z', ⟨hz', triv⟩, l⟩ := ((hq.and (normal.fine (p (a z)))).and (points.fine (a z))).exists
  have on {y x} (hx : x ∈ N.before y) :
      (((p y).restrict (N.before y)).restrict univ).2 x = (p y).2 x :=
    (restrict_at _ (mem_univ x)).trans (restrict_at _ hx)
  have off {y x} (hx : x ∉ N.before y) :
      (((p y).restrict (N.before y)).restrict univ).2 x = (N.iteration.Q x).largest :=
    (restrict_at _ (mem_univ x)).trans (((p y).restrict _).2.out hx)
  have e := hz.trans hz'.symm
  obtain ⟨r, h, h'⟩ := exists_union (p := p (a z)) (q := p (a z'))
    (congrArg (fun q ↦ q.1) e) fun x ↦ by
      by_cases hx : x ∈ N.before (a z')
      swap
      · exact .inl (triv x hx)
      by_cases k : x ∈ N.before (a z)
      · exact .inr (.inr ((on k).symm.trans ((congrArg (fun q ↦ q.2 x) e).trans (on hx))))
      exact .inr (.inl ((on hx).symm.trans ((congrArg (fun q ↦ q.2 x) e).symm.trans (off k))))
  exact ac _ _ (g.injective.ne (ne_of_lt l)) ⟨r, h, h'⟩

end Preparation

end TreeProperty.PartialMemory
