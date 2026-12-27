module

public import NoAronszajn.MitchellForcing.TheForcing
public import NoAronszajn.PreparedCardinals.PreparationOfACardinal

/-!
# Places and heights

At an index of the global iteration we force with a partial ordering which takes care of many
cardinals. In this chapter we fix the notation for these cardinals, and we decide what is defined
over what. The forcing itself follows in GlobalIteration/ForcingAtAnIndex. How the cardinals are
chosen does not matter here; this is the subject of GlobalIteration/Parameters.

Let an increasing sequence of inaccessible cardinals ξ_p be given, where p belongs to a well-ordered
set. We call them the *heights*. After the forcing every height ξ_p shall be the successor of a
regular cardinal, which we call its *predecessor*, and the tree property shall hold at ξ_p. What is
the predecessor of the first height? We need one more cardinal θ below all heights. It is the
cardinal at which the forcing at the index begins. So the index set consists of the heights and of a
smallest element ⊥, which belongs to θ. The elements of this set are the *places*.

Let p be a height. If there is a place q immediately before p, then ξ_p will become the successor of
ξ_q. Otherwise p is a limit of places. Let μ be the supremum of all ξ_q for the places q before p.
Since there are few places, μ is singular, and so it cannot be the predecessor of ξ_p. We take μ⁺ in
its place. This means that something has to be done for the trees of height μ⁺, too; it is the
reason why we study good singular cardinals.

**The idea.** Two things are done for every height ξ_p. First ξ_p is *prepared*, by the forcing of
PreparedCardinals/PreparationOfACardinal. Then there is a Mitchell-type forcing M(β,τ,ξ_p), where τ
is the predecessor of ξ_p. The cardinal θ is prepared as well, but the forcing at the index contains
no Mitchell-type forcing for θ. Two smaller cardinals b_p < a_p < ξ_p belong to the preparation of
ξ_p. They are larger than all cardinals which belong to the places before p.

What is defined over what? Let P be the forcing which has been performed before. The preparations
form an iteration with full support: the preparation at p is defined over P and the preparations at
all places before p. The Mitchell-type forcing for ξ_p is defined over the same partial ordering. So
it does not see the preparation of its own height, and it does not see the other Mitchell-type
forcings.

There remains the width β of the Cohen part. It has to be smaller than τ. Let q be the place
immediately before p, if there is one, and otherwise let q be the smallest place ⊥. We take β = a_q,
and the values of the Cohen conditions are names over P and the preparations before q. Why do we not
admit names over the preparation at q? Consider an embedding with critical point ξ_q. As β < ξ_q,
the Cohen part of the forcing for ξ_p is not absorbed by the preparation of ξ_q, and the embedding
has to be lifted to it separately. This is possible if there are fewer than ξ_q names for the values
of the conditions, and P with the preparations before q has indeed fewer than a_q elements.

How is this related to what is known? Cummings and Foreman were the first to obtain the tree
property at infinitely many successive cardinals. Starting from infinitely many supercompact
cardinals they get a model in which it holds at all ℵₙ with n ≥ 2. They iterate Mitchell-type
forcings for inaccessible cardinals ξ(0) < ξ(1) < ξ(2) < …, where each of these cardinals becomes
the successor of the preceding one. The difficulty is that the forcings overlap. The forcing for the
height ξ(n+1) begins with Cohen subsets of a cardinal which is smaller than ξ(n). So it is not
<ξ(n)-closed, it interferes with the trees of height ξ(n), and an embedding with critical point ξ(n)
has to be lifted to it, too. This cannot be avoided by another choice of the width.

The heights at an index form an iteration of this kind, with two changes. In the construction of
Cummings and Foreman every forcing is defined over all the preceding ones. Here the Mitchell-type
forcings do not see each other, because we also have to care for the successors of singular
cardinals, and the argument for them would not work otherwise. Secondly, they use a Laver function,
which tells the forcing for ξ(n) in advance what comes later. In our proof the preparations play
this role.

## Main definitions

* `PartialMemory.IndexData`: the cardinals which belong to one index.
* `PartialMemory.IndexData.Place`, `PartialMemory.IndexData.Height`: the places and the heights.
* `PartialMemory.IndexData.pred`: the predecessor of a height.
* `PartialMemory.IndexData.seat`: the place q whose cardinal a_q is the width for the height p.
* `PartialMemory.IndexData.line`: the iteration of the preparations.
* `PartialMemory.IndexData.LineOn`, `PartialMemory.IndexData.Before`: P with the preparations at the
  places in a given set, and before a given place.
* `PartialMemory.IndexData.parameters`: the parameters of the Mitchell-type forcing for a height.

## Main results

* `PartialMemory.IndexData.pred_reg`, `PartialMemory.IndexData.pred_lt_b`: the predecessor of ξ_p is
  regular, and it is smaller than b_p.
* `PartialMemory.IndexData.cof_supBefore_lt`: if p is a limit of places, then the supremum of the
  prepared cardinals before p is singular.
* `PartialMemory.IndexData.card_before_lt`: P with the preparations before p has fewer than a_p
  elements.
-/

@[expose] public section

open Cardinal Set Order TauCeti.Forcing
open scoped Classical
universe u
noncomputable section

namespace TreeProperty.PartialMemory
open Posets Iterations CohenByNames

/-! ### The cardinals

A preparation of ξ_p consists of the three cardinals b_p < a_p < ξ_p and of a function on ξ_p, which
tells us how large the partial orderings are which are offered by the lottery. So an index is given
by a family of preparations.
-/

/-- The cardinals which determine the forcing at one index. The heights are indexed by the linearly
ordered set H. There is a preparation for every height and for one more cardinal θ below them, which
belongs to ⊥. -/
structure IndexData (H : Type u) [LinearOrder H] where
  prep : WithBot H → Preparation.{u}
  b_inaccessible : ∀ j, (prep j).b.IsInaccessible
  /-- A prepared cardinal is smaller than all cardinals which belong to later places. -/
  ξ_lt_b : ∀ {i j}, i < j → (prep i).ξ < (prep j).b
  /-- There are few heights. -/
  card_heights_lt : #H < (prep ⊥).b

namespace IndexData
variable {H : Type u} [LinearOrder H] (N : IndexData H)

/-- The set of the heights. -/
abbrev Height (_ : IndexData H) := H

/-- The places: the smallest one belongs to θ, and the others are the heights. -/
abbrev Place (_ : IndexData H) := WithBot H

/-- The smallest prepared cardinal θ. -/
abbrev θ : Cardinal.{u} := (N.prep ⊥).ξ

/-- The prepared cardinals are strictly increasing. -/
theorem ξ_strictMono : StrictMono fun j : N.Place ↦ (N.prep j).ξ :=
  fun _ j h ↦ (N.ξ_lt_b h).trans (N.prep j).b_lt

/-- The prepared cardinal at a later place is not smaller. -/
theorem ξ_mono {i j : N.Place} (h : i ≤ j) : (N.prep i).ξ ≤ (N.prep j).ξ :=
  N.ξ_strictMono.monotone h

/-- The cardinal b which belongs to the first place is the smallest one. -/
theorem b_mono (j : N.Place) : (N.prep ⊥).b ≤ (N.prep j).b := by
  rcases eq_bot_or_bot_lt j with rfl | h
  · exact le_rfl
  exact ((N.prep ⊥).b_lt.trans (N.ξ_lt_b h)).le

/-- The cardinal a which belongs to the first place is the smallest one. -/
theorem a_mono (j : N.Place) : (N.prep ⊥).a ≤ (N.prep j).a := by
  rcases eq_bot_or_bot_lt j with rfl | h
  · exact le_rfl
  exact ((N.prep ⊥).below.trans (N.ξ_lt_b h)).le.trans (N.prep j).lt.le

/-- The width of the Cohen parts which belong to the place j: this is the cardinal a_j. -/
abbrev width (j : N.Place) : Cardinal.{u} := (N.prep j).a

/-- The width is a regular cardinal. -/
theorem width_reg (j : N.Place) : (N.width j).IsRegular := (N.prep j).base.isRegular

/-- It is smaller than the prepared cardinal. -/
theorem width_lt (j : N.Place) : N.width j < (N.prep j).ξ := (N.prep j).below

/-- It is larger than all prepared cardinals which belong to earlier places. -/
theorem ξ_lt_width {i j : N.Place} (h : i < j) : (N.prep i).ξ < N.width j :=
  (N.ξ_lt_b h).trans (N.prep j).lt

/-- There are few places. -/
theorem card_place_lt : #N.Place < (N.prep ⊥).b := by
  have inf := (N.b_inaccessible ⊥).aleph0_lt
  exact (mk_option (α := H)).trans_lt
    (add_lt_of_lt inf.le N.card_heights_lt (one_lt_aleph0.trans inf))

/-! ### The predecessor of a height

Every height p either comes immediately after a place q, or it is a limit of places. In the first
case the predecessor of ξ_p is ξ_q. In the second case it is μ⁺, where μ is the supremum of all
prepared cardinals before p.
-/

/-- The supremum of the prepared cardinals before p. -/
def supBefore (p : N.Place) : Cardinal.{u} := ⨆ q : Iio p, (N.prep q.val).ξ

/-- The predecessor of the height ξ_p: the preceding prepared cardinal, if there is one, and
otherwise the successor of the supremum of all prepared cardinals before p. -/
def pred (p : N.Height) : Cardinal.{u} :=
  if ∃ q : N.Place, q ⋖ p then N.supBefore p else succ (N.supBefore p)

/-- The place immediately before p, if there is one, and otherwise the smallest place. The width of
the Cohen part of the forcing for ξ_p belongs to this place. -/
def seat (p : N.Height) : N.Place := if h : ∃ q : N.Place, q ⋖ p then h.choose else ⊥

variable {N} {p : N.Height} {q : N.Place}

/-- The supremum is at least as large as every prepared cardinal before p. -/
theorem ξ_le_supBefore {i j : N.Place} (h : i < j) : (N.prep i).ξ ≤ N.supBefore j :=
  le_ciSup (f := fun q : Iio j ↦ (N.prep q.val).ξ) bddAbove_of_small ⟨i, h⟩

/-- If p is a limit, then the supremum is larger than all prepared cardinals before p. -/
theorem ξ_lt_supBefore {i j : N.Place} (h : IsSuccPrelimit j) (l : i < j) :
    (N.prep i).ξ < N.supBefore j := by
  obtain ⟨r, a, b⟩ := h.lt_iff_nonempty_Ioo.mp l
  exact (N.ξ_strictMono a).trans_le (ξ_le_supBefore b)

/-- If j comes immediately after q, then the supremum of the prepared cardinals before j is ξ_q. -/
theorem supBefore_of_covBy {j : N.Place} (h : q ⋖ j) : N.supBefore j = (N.prep q).ξ :=
  le_antisymm (ciSup_le' fun i ↦ N.ξ_mono (h.le_of_lt i.property)) (ξ_le_supBefore h.lt)

/-- If p comes immediately after q, then ξ_q is the predecessor of ξ_p. -/
theorem pred_of_covBy (h : q ⋖ (p : N.Place)) : N.pred p = (N.prep q).ξ :=
  (ite_eq_left ⟨q, h⟩).trans (supBefore_of_covBy h)

/-- In this case the width belongs to the place q. -/
theorem seat_of_covBy (h : q ⋖ (p : N.Place)) : N.seat p = q := by
  have e : ∃ q : N.Place, q ⋖ (p : N.Place) := ⟨q, h⟩
  exact (dite_eq_left e).trans (e.choose_spec.unique_left h)

/-- If p is a limit of places, then the predecessor is the successor of a supremum. -/
theorem pred_of_limit (h : IsSuccPrelimit (p : N.Place)) : N.pred p = succ (N.supBefore p) :=
  ite_eq_right fun ⟨q, e⟩ ↦ h q e

/-- In this case the width belongs to the smallest place. -/
theorem seat_of_limit (h : IsSuccPrelimit (p : N.Place)) : N.seat p = ⊥ :=
  dite_eq_right fun ⟨q, e⟩ ↦ h q e

variable (N)

/-- A height comes immediately after a place, or it is a limit of places. -/
theorem covBy_or_limit (p : N.Height) :
    (∃ q : N.Place, q ⋖ (p : N.Place)) ∨ IsSuccPrelimit (p : N.Place) :=
  or_iff_not_imp_left.mpr fun h q e ↦ h ⟨q, e⟩

/-- The width belongs to a place before p. -/
theorem seat_lt (p : N.Height) : N.seat p < p := by
  rcases N.covBy_or_limit p with ⟨q, h⟩ | h
  · exact (seat_of_covBy h).trans_lt h.lt
  exact (seat_of_limit h).trans_lt (WithBot.bot_lt_coe _)

/-- The predecessor of ξ_p is smaller than b_p. -/
theorem pred_lt_b (p : N.Height) : N.pred p < (N.prep p).b := by
  rcases N.covBy_or_limit p with ⟨q, h⟩ | h
  · exact (pred_of_covBy h).trans_lt (N.ξ_lt_b h.lt)
  have big := N.b_inaccessible p
  rw [pred_of_limit h]
  exact big.isSuccLimit.succ_lt (iSup_lt_of_lt_cof_ord
    ((((mk_set_le _).trans_lt N.card_place_lt).trans_le (N.b_mono p)).trans_eq
      big.isRegular.cof_ord.symm) fun q ↦ N.ξ_lt_b q.property)

/-- So it is smaller than ξ_p. -/
theorem pred_lt (p : N.Height) : N.pred p < (N.prep p).ξ := (N.pred_lt_b p).trans (N.prep p).b_lt

/-- The prepared cardinals before p are at most the predecessor of ξ_p. -/
theorem ξ_le_pred {i : N.Place} {p : N.Height} (h : i < p) : (N.prep i).ξ ≤ N.pred p := by
  refine (ξ_le_supBefore h).trans ?_
  unfold pred
  split
  · exact le_rfl
  exact le_succ _

/-- The predecessor is a regular cardinal. -/
theorem pred_reg (p : N.Height) : (N.pred p).IsRegular := by
  rcases N.covBy_or_limit p with ⟨q, h⟩ | h
  · exact pred_of_covBy h ▸ (N.prep q).high.isRegular
  rw [pred_of_limit h]
  exact isRegular_succ ((N.prep ⊥).high.aleph0_lt.le.trans (ξ_le_supBefore (WithBot.bot_lt_coe _)))

variable {N} in
/-- If p is a limit, then the cofinality of the supremum is at most the number of the places before
p. -/
theorem cof_supBefore_le {j : N.Place} (h : IsSuccPrelimit j) :
    (N.supBefore j).ord.cof ≤ #(Iio j) :=
  not_lt.mp fun l ↦ lt_irrefl _ (iSup_lt_of_lt_cof_ord l fun q ↦ ξ_lt_supBefore h q.property)

variable {N} in
/-- In particular the cofinality is smaller than all cardinals of the index, and the supremum is
singular. -/
theorem cof_supBefore_lt {p : N.Height} (h : IsSuccPrelimit (p : N.Place)) :
    (N.supBefore p).ord.cof < (N.prep ⊥).b ∧ (N.supBefore p).ord.cof < N.supBefore p :=
  have l := ((cof_supBefore_le h).trans (mk_set_le _)).trans_lt N.card_place_lt
  ⟨l, l.trans ((N.prep ⊥).b_lt.trans_le (ξ_le_supBefore (WithBot.bot_lt_coe p)))⟩

/-- The width of the Cohen part is smaller than the predecessor of ξ_p. -/
theorem width_seat_lt (p : N.Height) : N.width (N.seat p) < N.pred p :=
  (N.width_lt _).trans_le (N.ξ_le_pred (N.seat_lt p))

/-! ### The line of the preparations

We iterate the preparations along the set of all places, with full supports. Let P be the partial
ordering with which we begin. For an initial segment I of the set of places we get P with the
preparations in I, and if I is contained in I', then the larger partial ordering projects to the
smaller one.
-/

/-- The places before a. Here ⊤ stands for the end of the line, so that all places come before it.
-/
def below : WithTop N.Place → Set N.Place
  | ⊤ => univ
  | (i : N.Place) => Iio i

/-- They form an initial segment. -/
theorem isLowerSet_below : ∀ a, IsLowerSet (N.below a)
  | ⊤ => isLowerSet_univ
  | (i : N.Place) => .Iio i

/-- If a ≤ a', then the places before a also come before a'. -/
theorem below_mono : Monotone N.below
  | _, ⊤, _ => subset_univ _
  | (_ : N.Place), (_ : N.Place), h => Iio_subset_Iio (WithTop.coe_le_coe.mp h)

/-- If i is the place after j, then every place after j is at least i. -/
theorem next_le {j i : N.Place} (next : j ⋖ i) : ∀ {a : WithTop N.Place}, j < a → i ≤ a
  | ⊤, _ => le_top
  | (_ : N.Place), h => WithTop.coe_le_coe.mpr (next.ge_of_gt (WithTop.coe_lt_coe.mp h))

variable [WellFoundedLT H]

/-- The iteration of all preparations, with full supports. The preparation at the place j is defined
over P and the preparations at all places before j. -/
def line : UniformIteration N.Place where
  Q j := (N.prep j).forcing
  memory := Iio
  wf := wellFounded_lt
  trans h := Iio_subset_Iio (le_of_lt h)
  IsSupport _ := True
  sub _ _ := trivial
  union _ _ := trivial
  small _ := trivial

variable {N} in
/-- The initial segments are closed sets of places. -/
theorem isClosed_line {I : Set N.Place} (s : IsLowerSet I) : N.line.IsClosed I :=
  fun _ hi _ hj ↦ s (le_of_lt hj) hi

variable (P : Type u)

/-- P with the preparations at the places in I. -/
abbrev LineOn (I : Set N.Place) : Type u := N.line.On P I

/-- P with the preparations before the place j. -/
abbrev Before (j : N.Place) : Type u := N.LineOn P (Iio j)

variable {P}

/-- Let c be an inaccessible cardinal which is at least as large as the cardinal a of the first
place. If P has fewer than c elements, and all cardinals which belong to places in I are smaller
than c, then P with the preparations at the places in I has fewer than c conditions. -/
theorem card_lineOn_lt {c : Cardinal.{u}} (big : c.IsInaccessible) (ac : (N.prep ⊥).a ≤ c)
    (few : #P < c) {I : Set N.Place} (h : ∀ j ∈ I, (N.prep j).ξ < c) : #(N.LineOn P I) < c :=
  N.line.card_on_lt big few ((mk_set_le _).trans_lt ((N.card_place_lt.trans
    (N.prep ⊥).lt).trans_le ac)) fun j hj ↦ (N.prep j).card_forcing_le.trans_lt (h j hj)

variable (few : #P < (N.prep ⊥).a)

include few in
/-- If P has fewer than a_⊥ elements, then P with the preparations before j has fewer than a_j
elements. -/
theorem card_before_lt (j : N.Place) : #(N.Before P j) < (N.prep j).a :=
  N.card_lineOn_lt (N.prep j).base (N.a_mono j) (few.trans_le (N.a_mono j)) fun _ h ↦
    (N.ξ_lt_b h).trans (N.prep j).lt

variable [Preorder P] [OrderTop P]

variable {N} in
/-- If i is the place after j, then P with all preparations before i is the two-step iteration of P
with all preparations before j and the preparation of ξ_j. -/
abbrev nextIso {j i : N.Place} (next : j ⋖ i) :
    N.Before P i ≃o ((N.prep j).name (N.Before P j)).TwoStep :=
  UniformIteration.step (next.lt_iff_le_left.trans le_iff_eq_or_lt)

/-- For i ≤ j we may forget the preparations from i on. -/
abbrev between {i j : N.Place} (h : i ≤ j) : Posets.Projection (N.Before P j) (N.Before P i) :=
  (UniformIteration.part (isClosed_line (.Iio i)) (Iio_subset_Iio h)).take

/-- For a ≤ b we may forget the preparations from a on. Here one or both of the places may be the
end of the line. -/
abbrev forget {a b : WithTop N.Place} (h : a ≤ b) :
    Posets.Projection (N.LineOn P (N.below b)) (N.LineOn P (N.below a)) :=
  (UniformIteration.part (isClosed_line (N.isLowerSet_below a)) (N.below_mono h)).take

include few in
variable (P) in
/-- The parameters of the forcing M(β,τ,ξ) for the height ξ = ξ_p, where τ is the predecessor of ξ.
It is defined over P and the preparations before p. The values of the Cohen conditions are names
over P and the preparations before the place `seat p`, to which the width β belongs. -/
theorem parameters (p : N.Height) :
    MitchellParameters (N.between (P := P) (N.seat_lt p).le) (N.width (N.seat p)) (N.pred p)
      (N.prep p).ξ where
  fits := ⟨N.width_reg _, (N.prep p).high, (N.width_seat_lt p).trans (N.pred_lt p),
    (N.card_before_lt few p).trans (N.prep p).below,
    ((N.card_before_lt few (N.seat p)).trans (N.prep _).below).trans
      ((N.ξ_le_pred (N.seat_lt p)).trans_lt (N.pred_lt p))⟩
  low := N.pred_reg p
  lt := N.width_seat_lt p
  below := N.pred_lt p

end IndexData

end TreeProperty.PartialMemory
