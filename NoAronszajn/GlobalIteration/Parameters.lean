module

public import NoAronszajn.GlobalIteration.PlacesAndHeights
public import NoAronszajn.LargeCardinals.CardinalsWithMeasures

/-!
# The cardinals of the global iteration

Every step of the global iteration uses many large cardinals. In this chapter we choose all of them
at once, before a single forcing has been defined, and we prove the inequalities between them which
the rest of the proof will use.

We start from a Vopěnka cardinal T. By LargeCardinals/CardinalsWithMeasures there are unboundedly
many inaccessible cardinals below T with a Menas function, that is, a function which anticipates all
sets of size less than T. We take an increasing sequence s(α), for α < T, of such cardinals. The
cardinals which are prepared, and the cardinals on which their preparations depend, will be members
of this sequence.

What do we need? The iteration will have indices i = (t,d), which are ordered lexicographically. The
cardinal t is supposed to be the critical point of an embedding which respects given data, and d < t
is the length of a run which takes place at t (TerminalForcing). In GlobalIteration/PlacesAndHeights
we have seen which cardinals belong to one index. In the case of i = (t,d) the first heights form a
*row* of length d, whose members will be the sizes of the sets in a run, and they are followed by ω
more heights. There is one more cardinal θ below all of them. For each of these cardinals ξ there is
a preparation, and this needs two inaccessible cardinals b < a below ξ. We ask for two things. If i
comes before j, then all cardinals of i have to be smaller than those of j. And all cardinals which
belong to indices before t have to be smaller than t itself, since an embedding with critical point
t must not move them.

**The idea.** We let t range over the inaccessible cardinals which are closed under the sequence s,
that is, s(α) < t for all α < t. Let us call them *eligible*. The cardinals of the index (t,d) are
certain values s(t + d + α), where α has at most d elements; here t + d + α is the sum of ordinals.
Since d < t, these places of the sequence lie below the place t + d' for every cardinal d' > d, and
below every cardinal t' > t. So both requirements are met. That there are eligible cardinals with
embeddings as we need them is a consequence of Vopěnka's principle: it gives embeddings between
inaccessible cardinals which are closed under a function which we may prescribe.

## Main definitions

* `GlobalIteration.Parameters`: the sequence s.
* `GlobalIteration.Parameters.IsEligible`: the eligible cardinals.
* `GlobalIteration.SmallIndex`: the indices i = (t,d).
* `GlobalIteration.SmallIndex.prep`: the cardinals b < a < ξ which belong to θ and to the heights.
* `GlobalIteration.SmallIndex.indexData`: these cardinals in the form of
  GlobalIteration/PlacesAndHeights.
* `GlobalIteration.SmallIndex.length`, `GlobalIteration.SmallIndex.supHeights`: the third one of the
  last ω heights of i, called a_i, and the supremum ν_i of all heights.
* `GlobalIteration.SmallIndex.row`, `GlobalIteration.SmallIndex.last`: the heights in the row, and
  the last ω heights.

## Main results

* `GlobalIteration.exists_parameters`: below a Vopěnka cardinal there is such a sequence s.
* `GlobalIteration.Parameters.holdsAtClosurePoints_isEligible`: every inaccessible cardinal below T
  which is closed under a certain function is eligible.
* `GlobalIteration.SmallIndex.supHeights_lt_b`: if i comes before j, then all cardinals of i are
  smaller than those of j.
* `GlobalIteration.SmallIndex.supHeights_lt_of_isEligible`: the cardinals of (t,d) are smaller than
  every eligible cardinal above t.
* `GlobalIteration.SmallIndex.isSuccPrelimit_row`, `GlobalIteration.SmallIndex.iSup_row`: a limit in
  the row is a limit of places, and the heights of the row before it have the same supremum as all
  prepared cardinals before it.
-/

@[expose] public section

open Cardinal Set Order
open scoped Classical
universe u
noncomputable section

namespace TreeProperty.GlobalIteration

/-! ### A sequence of large cardinals

Let T be a Vopěnka cardinal. Then there are unboundedly many inaccessible cardinals t < T with a
function which anticipates all sets of size less than T. We choose an increasing sequence of length
T of such cardinals once and for all. All cardinals b < a < ξ which belong to preparations in the
global iteration are members of this sequence.
-/

/-- An increasing sequence s(α), for α < T, of inaccessible cardinals less than the inaccessible
cardinal T, such that on each of them some function anticipates all sets of size less than T. (The
values s(α) for larger ordinals α have no meaning.) -/
structure Parameters (T : Cardinal.{u}) where
  big : T.IsInaccessible
  s : Ordinal.{u} → Cardinal.{u}
  strict : StrictMono s
  lt : ∀ α < T.ord, s α < T
  above : ∀ α < T.ord, α.card < s α
  high : ∀ α < T.ord, (s α).IsInaccessible
  measures : ∀ α < T.ord, ∃ f : SizeFunction (s α), f.AnticipatesBelow T

/-- Every Vopěnka cardinal has such a sequence. -/
theorem exists_parameters {T : Cardinal.{u}} (v : NoAronszajn.IsVopenka T) :
    Nonempty (Parameters T) := by
  -- By recursion we choose s(α) above the cardinality of α and above all s(β), where β < α.
  obtain ⟨s, h, mono⟩ := exists_recursive_sequence (I := Ordinal.{u}) (fun α c ↦ α < T.ord →
      c < T ∧ α.card < c ∧ c.IsInaccessible ∧ ∃ f : SizeFunction c, f.AnticipatesBelow T)
    (fun _ _ ↦ (· < ·)) fun α s old _ ↦ by
    let b := max α.card (⨆ β : α.ToType, s β.toOrd)
    have up (β) : s β ≤ b := by
      have := le_ciSup (f := fun γ : α.ToType ↦ s γ.toOrd) bddAbove_of_small (Ordinal.ToType.mk β)
      exact (show s β ≤ _ by simpa using this).trans (le_max_right _ _)
    by_cases h : α < T.ord
    · have small : b < T := max_lt (lt_ord.mp h) (iSup_lt_of_lt_cof_ord
        ((mk_toType α).trans_lt ((lt_ord.mp h).trans_eq v.1.isRegular.cof_ord.symm))
          fun β ↦ (old β.toOrd (lt_trans β.toOrd.2 h)).1)
      obtain ⟨c, bc, cT, high, m⟩ := exists_anticipatesBelow v small
      exact ⟨c, fun _ ↦ ⟨cT, (le_max_left _ _).trans_lt bc, high, m⟩, fun β ↦ (up β).trans_lt bc⟩
    · exact ⟨succ b, fun h' ↦ (h h').elim, fun β ↦ (up β).trans_lt (lt_succ _)⟩
  exact ⟨⟨v.1, s, mono, fun α l ↦ (h α l).1, fun α l ↦ (h α l).2.1, fun α l ↦ (h α l).2.2.1,
    fun α l ↦ (h α l).2.2.2⟩⟩

/-! ### Eligible cardinals

An eligible cardinal t will be the critical point of an embedding under which the earlier part of
the iteration has to be fixed. So t has to be larger than all cardinals which are used before t.
This is the case if t is closed under the sequence s.
-/

namespace Parameters
variable {T t : Cardinal.{u}} (F : Parameters T)

/-- Say that t is eligible if and only if t < T is inaccessible and s(α) < t for all α < t. -/
structure IsEligible (t : Cardinal.{u}) : Prop where
  large : t.IsInaccessible
  admitted : t < T
  closed : ∀ α < t.ord, F.s α < t

/-- Every inaccessible cardinal which is closed under the function x ↦ s(x⁺) is eligible. -/
theorem holdsAtClosurePoints_isEligible : HoldsAtClosurePoints T F.IsEligible :=
  ⟨fun x ↦ F.s (succ x).ord, fun _ h ↦ F.lt _ (ord_lt_ord.mpr (F.big.isSuccLimit.succ_lt h)),
    fun _ l big c ↦ ⟨big, l, fun _ h ↦
      (F.strict (lt_ord.mpr (lt_succ _))).trans (c _ (lt_ord.mp h))⟩⟩

end Parameters

/-! ### The indices

An index of the global iteration is a pair (t,d) of an eligible cardinal t and an uncountable
cardinal d < t. The indices are ordered lexicographically.
-/

/-- An index: an eligible cardinal t together with an uncountable cardinal d < t. (Only regular d
will be used.) -/
structure IterationIndex {T : Cardinal.{u}} (F : Parameters T) where
  t : Cardinal.{u}
  d : Cardinal.{u}
  live : F.IsEligible t
  lt : d < t
  high : ℵ₀ < d

variable {T : Cardinal.{u}} {F : Parameters T}

namespace IterationIndex

/-- An index is determined by its two cardinals. -/
theorem injective : Function.Injective fun i : IterationIndex F ↦ toLex (i.t, i.d) := by
  rintro ⟨t, d, _⟩ ⟨t', d', _⟩ h
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp (toLex.injective h)
  rfl

/-- The lexicographic ordering of the indices. -/
instance : LinearOrder (IterationIndex F) := LinearOrder.lift' _ injective

/-- It is a well-ordering. -/
instance : WellFoundedLT (IterationIndex F) :=
  StrictMono.wellFoundedLT (f := fun i : IterationIndex F ↦ toLex (i.t, i.d)) fun _ _ h ↦ h

/-- There are at most T · T many indices. -/
instance : Small.{u} (IterationIndex F) :=
  small_of_injective (β := Iio T × Iio T)
    (f := fun i ↦ (⟨i.t, i.live.admitted⟩, ⟨i.d, i.lt.trans i.live.admitted⟩)) fun _ _ h ↦
      injective (congrArg toLex (Prod.ext (congrArg (fun p ↦ p.1.val) h)
        (congrArg (fun p ↦ p.2.val) h)))

end IterationIndex

/-- The set of all indices, as a type in the universe of our partial orderings. (An index is a pair
of cardinals, and so the structure `IterationIndex` lives in the next universe.) -/
abbrev SmallIndex (F : Parameters T) : Type u := Shrink.{u} (IterationIndex F)

namespace SmallIndex
variable (i j : SmallIndex F)

/-- The pair (t,d). -/
def toIndex : IterationIndex F := (equivShrink _).symm i

/-- The eligible cardinal t of the index i = (t,d). -/
abbrev t : Cardinal.{u} := i.toIndex.t

/-- The cardinal d of the index i = (t,d). -/
abbrev d : Cardinal.{u} := i.toIndex.d

/-- The cardinal t is eligible. -/
theorem live : F.IsEligible i.t := i.toIndex.live

/-- The cardinal d is smaller than t. -/
theorem d_lt : i.d < i.t := i.toIndex.lt

/-- The cardinal d is uncountable. -/
theorem aleph0_lt : ℵ₀ < i.d := i.toIndex.high

/-- Every eligible t and every uncountable d < t give us an index. -/
theorem exists_index {t d : Cardinal.{u}} (live : F.IsEligible t) (lt : d < t) (high : ℵ₀ < d) :
    ∃ i : SmallIndex F, i.t = t ∧ i.d = d :=
  ⟨equivShrink _ ⟨t, d, live, lt, high⟩, congrArg IterationIndex.t (Equiv.symm_apply_apply _ _),
    congrArg IterationIndex.d (Equiv.symm_apply_apply _ _)⟩

variable {i j} in
/-- The indices are ordered lexicographically. -/
theorem lt_iff : i < j ↔ i.t < j.t ∨ i.t = j.t ∧ i.d < j.d := Prod.Lex.lt_iff

variable {i j} in
/-- The eligible cardinal of a later index is not smaller. -/
theorem t_mono (h : i ≤ j) : i.t ≤ j.t :=
  h.eq_or_lt.elim (fun e ↦ e ▸ le_rfl) fun l ↦ (lt_iff.mp l).elim le_of_lt fun h ↦ h.1.le

variable {i j} in
/-- An index is determined by its two cardinals. -/
theorem ext (h : i.t = j.t) (h' : i.d = j.d) : i = j :=
  (equivShrink _).symm.injective (IterationIndex.injective (congrArg toLex (Prod.ext h h')))

/-! ### The cardinals of an index

Let i = (t,d). The heights of i are cardinals ξ_j, for j < d + ω, and there is one more cardinal θ <
ξ₀. For each of them, call it ξ, there will be a preparation, and this needs two inaccessible
cardinals b < a below ξ. All these cardinals are taken from the sequence s: if the prepared
cardinals are numbered in their natural order, beginning with 0 for θ, then the cardinals b, a and ξ
which belong to the number γ are the values s(t + d + ω·γ + n) for n = 0, 1, 2.
-/

/-- The first place of the sequence s which is used at i = (t,d). -/
def start : Ordinal.{u} := i.t.ord + i.d.ord

/-- The indices of the heights before the last ω heights. -/
abbrev Row : Type u := i.d.ord.ToType

/-- The indices of the heights: first an ordering of type d, and then ω many. -/
abbrev Height : Type u := i.Row ⊕ₗ ℕ

/-- The indices of the prepared cardinals: the smallest one belongs to θ, and the others to the
heights. -/
abbrev Place : Type u := WithBot i.Height

variable {i j}

/-- The ordinals t + d + α, where α has at most d elements, are smaller than every infinite cardinal
above t. -/
theorem start_add_lt_ord {c : Cardinal.{u}} (inf : ℵ₀ ≤ c) (h : i.t < c) {α : Ordinal.{u}}
    (hα : α.card ≤ i.d) : i.start + α < c.ord := by
  rw [lt_ord, start, Ordinal.card_add, Ordinal.card_add, card_ord, card_ord]
  exact add_lt_of_lt inf (add_lt_of_lt inf h (i.d_lt.trans h)) ((hα.trans_lt i.d_lt).trans h)

/-- They are smaller than t' + d' for every later index (t',d'). -/
theorem start_add_lt_start (h : i < j) {α : Ordinal.{u}} (hα : α.card ≤ i.d) :
    i.start + α < j.start := by
  rcases lt_iff.mp h with l | ⟨e, l⟩
  · exact (start_add_lt_ord j.live.large.aleph0_lt.le l hα).trans_le le_self_add
  rw [start, start, e, add_assoc]
  refine (add_lt_add_iff_left _).mpr (lt_ord.mpr ?_)
  rw [Ordinal.card_add, card_ord]
  exact add_lt_of_lt j.aleph0_lt.le l (hα.trans_lt l)

/-- They are smaller than T. -/
theorem start_add_lt {α : Ordinal.{u}} (hα : α.card ≤ i.d) : i.start + α < T.ord :=
  start_add_lt_ord F.big.aleph0_lt.le i.live.admitted hα

/-- There are d many places. -/
theorem card_place : #i.Place = i.d := by
  have inf := i.aleph0_lt.le
  have e : #i.Place = #(Option (i.Row ⊕ ℕ)) := mk_congr (Equiv.optionCongr ofLex)
  rw [e, mk_option, mk_sum, lift_uzero, mk_nat, lift_aleph0, mk_ord_toType]
  rw [add_eq_left inf inf, add_eq_left inf (one_le_aleph0.trans inf)]

/-- The ordinal ω · γ + n, where γ is the position of the place p. -/
def offset (p : i.Place) (n : ℕ) : Ordinal.{u} :=
  Ordinal.omega0 * Ordinal.typein (α := i.Place) (· < ·) p + n

/-- This ordinal has at most d elements. -/
theorem card_offset_le (p : i.Place) (n : ℕ) : (offset p n).card ≤ i.d := by
  have inf := i.aleph0_lt.le
  rw [offset, Ordinal.card_add, Ordinal.card_mul, Ordinal.card_omega0, Ordinal.card_nat]
  exact add_le_of_le inf (mul_le_of_le inf inf
    ((Ordinal.card_typein p).trans_le ((mk_subtype_le _).trans_eq card_place)))
    (natCast_lt_aleph0.le.trans inf)

/-- If the position of p is less than γ, then this ordinal is less than ω · γ. -/
theorem offset_lt_mul {p : i.Place} {γ : Ordinal.{u}}
    (h : Ordinal.typein (α := i.Place) (· < ·) p < γ) (n : ℕ) : offset p n < Ordinal.omega0 * γ :=
  ((add_lt_add_iff_left _).mpr (Ordinal.natCast_lt_omega0 n)).trans_le
    ((Ordinal.mul_succ _ _).symm.trans_le (mul_le_mul_right (succ_le_of_lt h) _))

/-- The ordinals which belong to p are smaller than those which belong to a later place. -/
theorem offset_lt {p q : i.Place} (h : p < q) (m n : ℕ) : offset p m < offset q n :=
  (offset_lt_mul ((Ordinal.typein_lt_typein _).mpr h) m).trans_le le_self_add

variable (i) in
/-- The preparation which belongs to a place p. For p = ⊥ the prepared cardinal is θ, and otherwise
it is the height ξ_p. -/
def prep (p : i.Place) : PartialMemory.Preparation.{u} :=
  have high (n) := F.high _ (start_add_lt (card_offset_le p n))
  have up {m n : ℕ} (h : m < n) : F.s (i.start + offset p m) < F.s (i.start + offset p n) :=
    F.strict ((add_lt_add_iff_left _).mpr ((add_lt_add_iff_left _).mpr (Nat.cast_lt.mpr h)))
  ⟨F.s (i.start + offset p 0), F.s (i.start + offset p 1), F.s (i.start + offset p 2),
    (high 0).isRegular, up one_pos, high 1, up one_lt_two, high 2,
    (F.measures _ (start_add_lt (card_offset_le p 2))).choose⟩

/-- The function of the preparation at p anticipates all sets of size less than T. -/
theorem prep_measures (p : i.Place) : (i.prep p).f.AnticipatesBelow T :=
  (F.measures _ (start_add_lt (card_offset_le p 2))).choose_spec

/-- The prepared cardinals are smaller than T. -/
theorem prep_lt (p : i.Place) : (i.prep p).ξ < T := F.lt _ (start_add_lt (card_offset_le p 2))

/-- Not only ξ and a, but also b is inaccessible. -/
theorem prep_b_inaccessible (p : i.Place) : (i.prep p).b.IsInaccessible :=
  F.high _ (start_add_lt (card_offset_le p 0))

/-- The cardinals which belong to a later place are larger. -/
theorem prep_lt_b {p q : i.Place} (h : p < q) : (i.prep p).ξ < (i.prep q).b :=
  F.strict ((add_lt_add_iff_left _).mpr (offset_lt h 2 0))

variable (i) in
/-- The closure b of the forcing at i = (t,d) is larger than t. -/
theorem t_lt_b : i.t < (i.prep ⊥).b := by
  refine lt_of_le_of_lt ?_ (F.above _ (start_add_lt (card_offset_le ⊥ 0)))
  rw [start, Ordinal.card_add, Ordinal.card_add, card_ord]
  exact le_self_add.trans le_self_add

variable (i) in
/-- There are fewer heights than the smallest cardinal b of the index has elements. -/
theorem card_height_lt : #i.Height < (i.prep ⊥).b :=
  ((mk_le_of_injective (WithBot.coe_injective (α := i.Height))).trans_eq card_place).trans_lt
    (i.d_lt.trans i.t_lt_b)

/-- The cardinals of the index i, in the form which is needed for the forcing at one index. -/
def indexData (i : SmallIndex F) : PartialMemory.IndexData i.Height where
  prep := i.prep
  b_inaccessible := prep_b_inaccessible
  ξ_lt_b := prep_lt_b
  card_heights_lt := i.card_height_lt

/-- All prepared cardinals are measurable. -/
theorem measurable (p : i.Place) : IsMeasurable (i.prep p).ξ :=
  .of_anticipatesBelow (i.prep p).high (prep_lt p) (prep_measures p)

/-! ### The length of an index

The last ω heights of i are called ξ_i(0) < ξ_i(1) < … Let a_i = ξ_i(2), and let ν_i be the supremum
of all heights of i. The cardinal a_i will be the length of the base which belongs to i. (We do not
take ξ_i(0), because it is convenient that all names which belong to the first two of these heights
are few in comparison with a_i.)
-/

variable (i) in
/-- The places which belong to the last ω heights. -/
def last (n : ℕ) : i.Height := toLex (.inr n)

variable (i) in
/-- The length a_i: the third one of the last ω heights. -/
abbrev length : Cardinal.{u} := (i.prep (i.last 2)).ξ

variable (i) in
/-- The supremum ν_i of all heights. -/
def supHeights : Cardinal.{u} := ⨆ n : ℕ, (i.prep (i.last n)).ξ

/-- All prepared cardinals of i are smaller than ν_i. -/
theorem prep_lt_sup (p : i.Place) : (i.prep p).ξ < i.supHeights := by
  obtain ⟨n, h⟩ : ∃ n, p < (i.last n : i.Place) := by
    obtain _ | p := p
    · exact ⟨0, WithBot.bot_lt_coe _⟩
    obtain ⟨p | n, rfl⟩ := toLex.surjective p
    · exact ⟨0, WithBot.coe_lt_coe.mpr (Sum.Lex.inl_lt_inr _ _)⟩
    exact ⟨n+1, WithBot.coe_lt_coe.mpr (Sum.Lex.inr_lt_inr_iff.mpr n.lt_succ_self)⟩
  exact ((prep_lt_b h).trans (i.prep _).b_lt).trans_le
    (le_ciSup (f := fun n : ℕ ↦ (i.prep (i.last n)).ξ) bddAbove_of_small n)

variable (i) in
/-- An ordinal beyond all places of the sequence s which are used at i. -/
def stop : Ordinal.{u} := Ordinal.omega0 * Ordinal.type (α := i.Place) (· < ·)

/-- This ordinal has at most d elements. -/
theorem card_stop_le : i.stop.card ≤ i.d := by
  rw [stop, Ordinal.card_mul, Ordinal.card_omega0, Ordinal.card_type, card_place]
  exact mul_le_of_le i.aleph0_lt.le i.aleph0_lt.le le_rfl

/-- So ν_i is at most the value of s at this place. -/
theorem supHeights_le : i.supHeights ≤ F.s (i.start + i.stop) := ciSup_le' fun n ↦
  (F.strict ((add_lt_add_iff_left _).mpr
    (offset_lt_mul (p := (i.last n : i.Place)) (Ordinal.typein_lt_type _ _) 2))).le

/-- In particular ν_i is smaller than T. -/
theorem supHeights_lt : i.supHeights < T :=
  supHeights_le.trans_lt (F.lt _ (start_add_lt card_stop_le))

/-- If i comes before j, then all cardinals of i are smaller than those of j. -/
theorem supHeights_lt_b (h : i < j) : i.supHeights < (j.prep ⊥).b :=
  supHeights_le.trans_lt (F.strict ((start_add_lt_start h card_stop_le).trans_le le_self_add))

/-- The supremum of the heights of a later index is not smaller. -/
theorem supHeights_mono (h : i ≤ j) : i.supHeights ≤ j.supHeights :=
  h.eq_or_lt.elim (fun e ↦ e ▸ le_rfl) fun l ↦
    ((supHeights_lt_b l).trans ((j.prep ⊥).b_lt.trans (prep_lt_sup _))).le

/-- If the eligible cardinal of i is smaller than the eligible cardinal c, then all cardinals of i
are smaller than c. -/
theorem supHeights_lt_of_isEligible {c : Cardinal.{u}} (hc : F.IsEligible c) (h : i.t < c) :
    i.supHeights < c :=
  supHeights_le.trans_lt (hc.closed _ (start_add_lt_ord hc.large.aleph0_lt.le h card_stop_le))

/-- The length of i = (t,d) is larger than t. -/
theorem t_lt_length : i.t < i.length :=
  i.t_lt_b.trans ((i.prep ⊥).b_lt.trans ((prep_lt_b (WithBot.bot_lt_coe _)).trans (i.prep _).b_lt))

/-- Later indices have a larger length. -/
theorem length_strictMono : StrictMono (length : SmallIndex F → Cardinal.{u}) := fun _ j h ↦
  (prep_lt_sup _).trans ((supHeights_lt_b h).trans ((j.prep ⊥).b_lt.trans
    ((prep_lt_b (WithBot.bot_lt_coe _)).trans (j.prep _).b_lt)))

/-! ### The row of the first heights

Let i = (t,d). The first d heights of i form a row, which is indexed by the ordinals a < d. In the
applications the sizes of the sets in a run of length d will be the cardinals of this row. We need
the following: heights which are neighbours in the row are also neighbours among all places; a limit
in the row is a limit of places; and before such a limit the heights in the row have the same
supremum as all prepared cardinals. The first one of the last ω heights is a limit of places, too,
and after it there are no further limits.
-/

section
open PartialMemory.IndexData
variable (i)

/-- The a-th height of i, for a < d. -/
def row (a : i.Row) : i.Height := toLex (.inl a)

/-- There is no last height in the row, since d is a cardinal. -/
instance : NoMaxOrder i.Row := Cardinal.noMaxOrder i.aleph0_lt.le

/-- The row is not empty. -/
instance : Nonempty i.Row :=
  mk_ne_zero_iff.mp ((mk_ord_toType i.d).trans_ne (aleph0_pos.trans i.aleph0_lt).ne')

variable {i}

/-- The heights in the row are in their natural order. -/
theorem row_lt_iff {a b : i.Row} : (i.row a : i.Place) < i.row b ↔ a < b :=
  WithBot.coe_lt_coe.trans Sum.Lex.inl_lt_inl_iff

/-- They come before the last ω heights. -/
theorem row_lt_last (a : i.Row) (n : ℕ) : (i.row a : i.Place) < i.last n :=
  WithBot.coe_lt_coe.mpr (Sum.Lex.inl_lt_inr _ _)

/-- The last ω heights are in their natural order. -/
theorem last_lt_iff {m n : ℕ} : (i.last m : i.Place) < i.last n ↔ m < n :=
  WithBot.coe_lt_coe.trans Sum.Lex.inr_lt_inr_iff

/-- Every place is ⊥, a height in the row, or one of the last heights. -/
theorem place_cases (p : i.Place) : p = ⊥ ∨ (∃ a, p = i.row a) ∨ ∃ n, p = i.last n := by
  obtain _ | p := p
  · exact .inl rfl
  obtain ⟨p | n, rfl⟩ := toLex.surjective p
  · exact .inr (.inl ⟨p, rfl⟩)
  exact .inr (.inr ⟨n, rfl⟩)

/-- The places before the b-th height are ⊥ and the a-th heights, for a < b. -/
theorem lt_row_cases {p : i.Place} {b : i.Row} (h : p < i.row b) :
    p = ⊥ ∨ ∃ a < b, p = i.row a := by
  rcases place_cases p with rfl | ⟨a, rfl⟩ | ⟨n, rfl⟩
  · exact .inl rfl
  · exact .inr ⟨a, row_lt_iff.mp h, rfl⟩
  exact ((row_lt_last b n).not_gt h).elim

/-- The first height comes next after ⊥. -/
theorem bot_covBy_row {a : i.Row} (h : IsMin a) : (⊥ : i.Place) ⋖ i.row a :=
  ⟨WithBot.bot_lt_coe _, fun p l q ↦ by
    rcases lt_row_cases q with rfl | ⟨b, g, _⟩
    · exact lt_irrefl _ l
    exact h.not_lt g⟩

/-- If b comes next after a, then the same is true for the heights. -/
theorem row_covBy_row {a b : i.Row} (h : a ⋖ b) : (i.row a : i.Place) ⋖ i.row b :=
  ⟨row_lt_iff.mpr h.lt, fun p l q ↦ by
    rcases lt_row_cases q with rfl | ⟨c, g, rfl⟩
    · exact not_lt_bot l
    exact h.2 (row_lt_iff.mp l) g⟩

/-- The last ω heights are neighbours of each other. -/
theorem last_covBy_last (n : ℕ) : (i.last n : i.Place) ⋖ i.last (n+1) :=
  ⟨last_lt_iff.mpr n.lt_succ_self, fun p l q ↦ by
    rcases place_cases p with rfl | ⟨c, rfl⟩ | ⟨m, rfl⟩
    · exact not_lt_bot l
    · exact (row_lt_last c n).not_gt l
    have := last_lt_iff.mp l
    have := last_lt_iff.mp q
    omega⟩

/-- If b < d is a limit ordinal, then the b-th height is a limit of places. -/
theorem isSuccPrelimit_row {b : i.Row} (h : IsSuccLimit b) :
    IsSuccPrelimit (i.row b : i.Place) := by
  intro p q
  rcases lt_row_cases q.lt with rfl | ⟨a, l, rfl⟩
  · obtain ⟨a, l⟩ := not_isMin_iff.mp h.not_isMin
    exact q.2 (WithBot.bot_lt_coe (i.row a)) (row_lt_iff.mpr l)
  obtain ⟨c, l, g⟩ := h.isSuccPrelimit.lt_iff_nonempty_Ioo.mp l
  exact q.2 (row_lt_iff.mpr l) (row_lt_iff.mpr g)

/-- The first one of the last ω heights is a limit of places. -/
theorem isSuccPrelimit_last : IsSuccPrelimit (i.last 0 : i.Place) := by
  intro p q
  rcases place_cases p with rfl | ⟨a, rfl⟩ | ⟨n, rfl⟩
  · exact q.2 (WithBot.bot_lt_coe (i.row (Classical.arbitrary _))) (row_lt_last _ 0)
  · obtain ⟨b, l⟩ := exists_gt a
    exact q.2 (row_lt_iff.mpr l) (row_lt_last b 0)
  exact Nat.not_lt_zero _ (last_lt_iff.mp q.lt)

/-- There are no later limits. -/
theorem le_last_of_isSuccPrelimit {p : i.Height} (h : IsSuccPrelimit (p : i.Place)) :
    p ≤ i.last 0 := by
  rcases place_cases (p : i.Place) with e | ⟨a, e⟩ | ⟨_ | n, e⟩
  · exact (WithBot.coe_ne_bot e).elim
  · exact WithBot.coe_le_coe.mp (e.trans_le (row_lt_last a 0).le)
  · exact WithBot.coe_le_coe.mp e.le
  exact (h _ (e ▸ last_covBy_last n)).elim

/-- If the width for the height p belongs to a place which is at most the first one of the last
heights, then p is at most the second one. -/
theorem le_last_one {p : i.Height} (h : i.indexData.seat p ≤ i.last 0) :
    (p : i.Place) ≤ i.last 1 := by
  rcases i.indexData.covBy_or_limit p with ⟨q, e⟩ | e
  · rw [seat_of_covBy e] at h
    exact e.ge_of_gt (h.trans_lt (last_lt_iff.mpr one_pos))
  exact (WithBot.coe_le_coe.mpr (le_last_of_isSuccPrelimit e)).trans (last_lt_iff.mpr one_pos).le

variable (i)

/-- A set whose size is the a-th height. -/
abbrev sizeSet (a : i.Row) : Type u := Idx (i.prep (i.row a)).ξ

/-- The supremum of θ and of the heights in the row. -/
abbrev sup : Cardinal.{u} := i.indexData.supBefore (i.last 0)

variable {i}

/-- The sizes of these sets are strictly increasing. -/
theorem card_sizeSet_strict {a b : i.Row} (h : a < b) : #(i.sizeSet a) < #(i.sizeSet b) := by
  rw [mk_ord_toType, mk_ord_toType]
  exact i.indexData.ξ_strictMono (row_lt_iff.mpr h)

/-- They are smaller than the supremum of θ and of the heights in the row. -/
theorem card_sizeSet_lt (a : i.Row) : #(i.sizeSet a) < i.sup :=
  (mk_ord_toType _).trans_lt (ξ_lt_supBefore isSuccPrelimit_last (row_lt_last a 0))

/-- They are larger than t. -/
theorem t_lt_card_sizeSet (a : i.Row) : i.t < #(i.sizeSet a) :=
  (i.t_lt_b.trans ((i.prep ⊥).b_lt.trans
    (i.indexData.ξ_strictMono (WithBot.bot_lt_coe _)))).trans_eq (mk_ord_toType _).symm

/-- If b is a limit, then the heights in the row before b have the same supremum as all prepared
cardinals before the b-th height. -/
theorem iSup_row {b : i.Row} (h : IsSuccLimit b) :
    (⨆ a : Iio b, #(i.sizeSet a.val)) = i.indexData.supBefore (i.row b) := by
  simp only [mk_ord_toType]
  refine le_antisymm (ciSup_le' fun a ↦ ξ_le_supBefore (N := i.indexData)
    (row_lt_iff.mpr a.property)) (ciSup_le' fun ⟨p, hp⟩ ↦ ?_)
  have ub {a : i.Row} (l : a < b) := le_ciSup (f := fun a : Iio b ↦ (i.prep (i.row a.val)).ξ)
    bddAbove_of_small ⟨a, l⟩
  rcases lt_row_cases hp with rfl | ⟨a, l, rfl⟩
  · obtain ⟨a, l⟩ := not_isMin_iff.mp h.not_isMin
    exact (i.indexData.ξ_strictMono (WithBot.bot_lt_coe _)).le.trans (ub l)
  exact ub l

/-- The heights in the row are cofinal in their supremum. -/
theorem exists_lt_card_sizeSet {w : Cardinal.{u}} (h : w < i.sup) : ∃ a, w < #(i.sizeSet a) := by
  obtain ⟨⟨p, hp⟩, l⟩ := exists_lt_of_lt_ciSup' h
  rcases place_cases p with rfl | ⟨a, rfl⟩ | ⟨n, rfl⟩
  · exact ⟨Classical.arbitrary _, (l.trans
      (i.indexData.ξ_strictMono (WithBot.bot_lt_coe _))).trans_eq (mk_ord_toType _).symm⟩
  · exact ⟨a, l.trans_eq (mk_ord_toType _).symm⟩
  exact (Nat.not_lt_zero _ (last_lt_iff.mp hp)).elim

end

end SmallIndex

end TreeProperty.GlobalIteration
