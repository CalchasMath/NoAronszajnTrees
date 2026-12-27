module

public import NoAronszajn.GlobalIteration.ForcingAtAnIndex
public import NoAronszajn.GlobalIteration.Parameters
public import NoAronszajn.TerminalForcing.ActionOfAnEmbedding
public import NoAronszajn.TerminalForcing.Candidates

/-!
# The global iteration

For every index i = (t,d) we have a forcing Q̇_i. In this chapter we put these forcings into one
iteration, and we collect what the rest of the proof has to know about its initial segments. Most of
this follows from the general theory in PreparedCardinals/UniformIterations. We have to choose the
supports, and we have to compare the cardinals which belong to different indices.

Let us recall from GlobalIteration/Parameters what we need. An index is a pair i = (t,d), where t is
an eligible cardinal and d < t is an uncountable cardinal. The indices are ordered
lexicographically, and this is a well-ordering. The smallest cardinal of the index i is b_i, and the
largest one is ν_i, the supremum of the heights. We have t < b_i < ν_i. If i comes before j, then
ν_i < b_j, and if c is an eligible cardinal above t, then ν_i < c.

**The idea.** The indices themselves are the places of the iteration, and an index remembers all
smaller ones. Let P_i be the iteration below the index i, and let W_i = P_i ∗ Q̇_i be the iteration
up to and including i. The forcing Q̇_i has a definition which makes sense over every partial
ordering with at most b_i elements, and it is always <b_i-directed closed. So all we have to do
first is to count: there are fewer than b_i indices before i, and at each of them there are fewer
than b_i conditions.

Which supports shall we take? Two requirements have to be met. On the one hand the supports must be
large. What comes after the index i has to be closed for directed sets of fewer than ν_i conditions,
and therefore a union of fewer than ν_i supports has to be a support, at least if all their members
come after i. On the other hand, the supports must be small. Let t be an eligible cardinal. In the
master condition argument of TerminalForcing/PlacesForRuns the conditions at the places before t
have to be coded by bounded sets of ordinals below t, so that they are not moved by an embedding
with critical point t. This is possible if every condition has fewer than t non-trivial coordinates
before t. As in Easton's theorem, we take this property as the definition: a support has fewer than
t members before t, for every eligible cardinal t. It is not difficult to see that both requirements
are met. If all members of fewer than κ supports have closure at least κ, and if one of them lies
before the eligible cardinal t, then κ < t, and since t is regular, the union has fewer than t
members before t.

What do we gain? First of all, the completions of the partial orderings W_i form a system of bases
for the terminal forcing; the embeddings are induced by the restrictions of conditions, and the
length of the base at i is the cardinal a_i. Secondly, if i comes before j, then W_j is covered by
the product of W_i with a <ν_i-directed closed partial ordering of the ground model. This is the
usual argument with term forcing. For P_j in place of W_j we shall need the tail itself, and here
the closure is better: it exceeds the size of W_i. Finally, let i = (t,d). If we cut the iteration
not at an index but at the eligible cardinal t, then we see that W_i has the form R ∗ Q̇ which is
needed for the master condition argument. The conditions of R, the iteration at the places before t,
are coded by bounded sets of ordinals below t, and Q̇ is forced to be <t-directed closed. If r > t
is another eligible cardinal, then the part before r projects to W_i.

## Main definitions

* `GlobalIteration.Parameters.iteration`: the global iteration.
* `GlobalIteration.SmallIndex.IterationBelow`, `GlobalIteration.SmallIndex.IterationUpTo`: the
  partial orderings P_i and W_i.
* `GlobalIteration.bases`: the completions of the partial orderings W_i, a system of bases.
* `GlobalIteration.SmallIndex.siteOf`: the partial ordering W_i as seen from its eligible cardinal.

## Main results

* `GlobalIteration.SmallIndex.prior_lt_b`: P_i has fewer than b_i elements.
* `GlobalIteration.SmallIndex.numericalAssumptions_bases`: the bases have fewer than T elements, and
  their lengths are regular cardinals below T.
* `GlobalIteration.SmallIndex.exists_tail`: for k < i, the rest of P_i after W_k.
* `GlobalIteration.SmallIndex.tail`: for i ≤ j, W_j is covered by the product of W_i with a closed
  partial ordering.
* `GlobalIteration.SmallIndex.projectsToEarlier`: for t < r, the part before r projects to W_i.
-/

@[expose] public section

open Cardinal Set Order TauCeti.Forcing
open scoped Classical
universe u
noncomputable section

namespace TreeProperty.GlobalIteration
open Posets Iterations UniformIteration
variable {T : Cardinal.{u}} {F : Parameters T}

/-! ### The iteration

We define the global iteration by means of PreparedCardinals/UniformIterations. For every index i we
have the uniform forcing Q̇_i of GlobalIteration/ForcingAtAnIndex, and i remembers all smaller
indices.
-/

/-- The global iteration. At every index i we force with Q̇_i, which is defined over the iteration
on all smaller indices. A support has fewer than c members before c, for every eligible cardinal c.
-/
def Parameters.iteration (F : Parameters T) : UniformIteration (SmallIndex F) :=
  .easton (t := SmallIndex.t) (E := {c | F.IsEligible c}) (fun _ h ↦ h.large.isRegular)
    (fun i ↦ i.indexData.forcing) Iio wellFounded_lt fun h ↦ Iio_subset_Iio (le_of_lt h)

/-- The initial segments are closed. -/
theorem isClosed {A : Set (SmallIndex F)} (a : IsLowerSet A) : F.iteration.IsClosed A :=
  fun _ hi _ hj ↦ a (le_of_lt hj) hi

namespace SmallIndex
variable (i : SmallIndex F) {j k : SmallIndex F}

/-- The partial ordering P_i, the iteration below the index i. -/
abbrev IterationBelow : Type u := F.iteration.On PUnit.{u+1} (Iio i)

/-- The partial ordering W_i, the iteration up to and including the index i. -/
abbrev IterationUpTo : Type u := F.iteration.On PUnit.{u+1} (Iic i)

/-! ### The number of conditions

Let χ be an inaccessible cardinal above t, where i = (t,d). An index up to i consists of two
cardinals which are at most t, and so there are fewer than χ of them. If moreover all cardinals of
these indices are smaller than χ, then there are fewer than χ conditions at each of them. So the
iteration has fewer than χ conditions. We apply this to χ = b_i and the iteration below i.
-/

variable {i}

/-- If χ is an inaccessible cardinal above t, then there are fewer than χ indices up to i. -/
theorem card_Iic_lt {χ : Cardinal.{u}} (big : χ.IsInaccessible) (h : i.t < χ) : #(Iic i) < χ := by
  let f (j : Iic i) : Idx (succ i.t) × Idx (succ i.t) :=
    (Ordinal.ToType.mk ⟨j.val.t.ord, ord_lt_ord.mpr (lt_succ_of_le (t_mono j.property))⟩,
      Ordinal.ToType.mk ⟨j.val.d.ord, ord_lt_ord.mpr
        (lt_succ_of_le (j.val.d_lt.le.trans (t_mono j.property)))⟩)
  have inj : Function.Injective f := fun j k e ↦ by
    obtain ⟨a, b⟩ := Prod.mk.inj e
    exact Subtype.ext (SmallIndex.ext
      (ord_injective (congrArg Subtype.val (Ordinal.ToType.mk.injective a)))
      (ord_injective (congrArg Subtype.val (Ordinal.ToType.mk.injective b))))
  have lt := (mk_ord_toType (succ i.t)).trans_lt (big.isSuccLimit.succ_lt h)
  exact (mk_le_of_injective inj).trans_lt (prod_small big.aleph0_lt.le lt lt)

/-- If χ > ν_i is an inaccessible cardinal, then the forcing at i has fewer than χ conditions. -/
theorem card_forcing_lt {χ : Cardinal.{u}} (big : χ.IsInaccessible) (h : i.supHeights < χ) :
    #i.indexData.forcing.Condition < χ :=
  i.indexData.card_forcing_lt big fun p ↦ (prep_lt_sup p).trans h

/-- Let χ be an inaccessible cardinal above t. If A is a set of indices up to i, and if ν_j < χ for
all j in A, then the iteration at the places in A has fewer than χ conditions. -/
theorem card_iteration_lt {χ : Cardinal.{u}} (big : χ.IsInaccessible) (h : i.t < χ)
    {A : Set (SmallIndex F)} (sub : A ⊆ Iic i) (lt : ∀ j ∈ A, j.supHeights < χ) :
    #(F.iteration.On PUnit.{u+1} A) < χ :=
  F.iteration.card_on_lt big (mk_punit.trans_lt (one_lt_aleph0.trans big.aleph0_lt))
    ((mk_le_mk_of_subset sub).trans_lt (card_Iic_lt big h)) fun j hj ↦
      j.card_forcing_lt big (lt j hj)

/-- If χ > ν_i is an inaccessible cardinal, then W_i has fewer than χ elements. -/
theorem card_iterationUpTo_lt {χ : Cardinal.{u}} (big : χ.IsInaccessible) (h : i.supHeights < χ) :
    #i.IterationUpTo < χ :=
  card_iteration_lt big ((i.t_lt_b.trans ((i.prep ⊥).b_lt.trans (prep_lt_sup _))).trans h) le_rfl
    fun _ hj ↦ (supHeights_mono hj).trans_lt h

variable (i)

/-- P_i has fewer than b_i elements. -/
theorem prior_lt_b : #i.IterationBelow < (i.prep ⊥).b :=
  card_iteration_lt (prep_b_inaccessible ⊥) i.t_lt_b Iio_subset_Iic_self fun _ ↦ supHeights_lt_b

/-- So it also has fewer elements than the width at the first place of i. -/
theorem prior_lt_a : #i.IterationBelow < (i.prep ⊥).a := i.prior_lt_b.trans (i.prep ⊥).lt

/-- The name for the forcing Q̇_i. -/
abbrev name := i.indexData.name i.IterationBelow i.prior_lt_a

/-- This is the name with which the iteration goes on at the place i. -/
theorem iterand_eq : F.iteration.iterand PUnit.{u+1} i = i.name :=
  i.indexData.forcing_rel i.IterationBelow i.prior_lt_a _

/-- W_i is the two-step iteration P_i ∗ Q̇_i. -/
def iterationUpToIso : i.IterationUpTo ≃o i.name.TwoStep :=
  (step (show ∀ {j}, j ≤ i ↔ j = i ∨ j < i from le_iff_eq_or_lt)).trans {
    toEquiv := Equiv.refl _
    map_rel_iff' := and_congr_right' (iff_of_eq (congrArg (fun R ↦ PosetName.le R _ _ _)
      i.iterand_eq.symm)) }

variable {i}

/-! ### The bases

If i ≤ j, then we restrict the conditions of W_j to the indices up to i. The completions of the
partial orderings W_i, with the homomorphisms which belong to these projections, are the bases for
the terminal forcing. The length of the base at i is the cardinal a_i.
-/

/-- For i ≤ j, the projection from W_j to W_i. -/
def projection (h : i ≤ j) : Projection j.IterationUpTo i.IterationUpTo :=
  (part (isClosed (.Iic i)) (Iic_subset_Iic.mpr h)).take

/-- Every condition of W_i can be extended trivially, and so this projection has a dense image. -/
theorem projection_onto (h : i ≤ j) : (projection h).HasDenseImage :=
  (part (isClosed (.Iic i)) (Iic_subset_Iic.mpr h)).onto

/-- For k < i, the projection from P_i to W_k. -/
def projectionBelow (h : k < i) : Projection i.IterationBelow k.IterationUpTo :=
  (part (isClosed (.Iic k)) (Iic_subset_Iio.mpr h)).take

/-- For i ≤ j, the embedding of the completion of W_i in the completion of W_j. -/
def toLonger (h : i ≤ j) :
    CompleteLatticeHom (RegularCompletion i.IterationUpTo) (RegularCompletion j.IterationUpTo) :=
  BV.inducedHom (projection h) regularCompletionMap regularCompletionMap

/-- A condition p of W_j lies below the image of x if and only if its restriction to the indices up
to i lies below x. -/
theorem le_toLonger_iff (h : i ≤ j) (x : RegularCompletion i.IterationUpTo) (p : j.IterationUpTo) :
    regularCompletionMap p ≤ toLonger h x ↔ regularCompletionMap (projection h p) ≤ x :=
  BV.le_inducedHom_iff _ _ _ _ _

variable (F) in
/-- The system of bases for the terminal forcing. -/
@[reducible] def _root_.TreeProperty.GlobalIteration.bases : TerminalForcing.BaseSystem where
  I := SmallIndex F
  length := SmallIndex.length
  B i := RegularCompletion i.IterationUpTo
  toLonger h := toLonger (length_strictMono.le_iff_le.mp h)
  toLonger_refl _ x := completion_ext regularCompletionMap fun p ↦
    (le_toLonger_iff le_rfl x p).trans (by rw [show projection le_rfl p = p from restrict_self p])
  toLonger_comp e f x := completion_ext regularCompletionMap fun p ↦ by
    rw [le_toLonger_iff, le_toLonger_iff, le_toLonger_iff]
    exact iff_of_eq (congrArg (regularCompletionMap · ≤ x)
      (restrict_restrict (Iic_subset_Iic.mpr (length_strictMono.le_iff_le.mp e)) p))
  toLonger_injective _ := inducedHom_injective _ _ (projection_onto _)

variable (F) in
/-- The bases have fewer than T elements, and their lengths are regular cardinals below T. -/
theorem numericalAssumptions_bases : TerminalForcing.NumericalAssumptions (bases F) T where
  inaccessible := F.big
  injective := length_strictMono.injective
  length_lt _ := prep_lt _
  regular i := (i.prep _).high.isRegular
  mk_base_lt _ := completion_small F.big regularCompletionMap
    (card_iterationUpTo_lt F.big supHeights_lt)

/-! ### What comes after an index

We cut the iteration at an initial segment A. If κ ≤ b_j for all places j after A, then the tail is
forced to be <κ-directed closed. For the places up to an index k this is true with κ = ν_k. For the
iteration below i we also need that the closure exceeds the size of W_k. This is no problem, because
W_k is an initial segment of P_j for every place j after k.
-/

/-- Let A be an initial segment, and let κ ≤ b_j for all places j in B \ A. Then the tail of the
iteration on B after A is forced to be <κ-directed closed. -/
theorem tail_directedClosed {κ : Cardinal.{u}} {A B : Set (SmallIndex F)} (a : IsLowerSet A)
    (le : ∀ j ∈ B \ A, κ ≤ (j.prep ⊥).b) :
    (F.iteration.tail (P := PUnit.{u+1}) (B \ A) (isClosed a)).IsDirectedClosed κ :=
  UniformIteration.tail_directedClosed _ (fun _ hj _ hk ↦ lt_of_not_ge fun l ↦ hj.2 (a l hk))
    (fun j hj ↦ j.iterand_eq ▸ (j.indexData.name_directedClosed _ j.prior_lt_a).mono (le j hj))
    fun _ few _ ok sub ↦ .iUnion (fun _ (h : F.IsEligible _) ↦ h.large.isRegular) few ok
      fun n j hj _ hc l ↦
      (le j (sub n hj)).trans ((j.prep ⊥).b_lt.trans ((prep_lt_sup _).trans
        (supHeights_lt_of_isEligible hc l))).le

/-- Let k come before i. Then P_i is a two-step iteration W_k ∗ Q̇, where Q̇ is forced to be
<λ⁺-directed closed, for λ the maximum of ν_k and the size of W_k. Here we regard W_k as the
two-step iteration P_k ∗ Q̇_k. Moreover Q̇ is not empty, and it has at most as many conditions as
P_i. -/
theorem exists_tail (h : k < i) : ∃ (X : Type u) (S : PosetName k.name.TwoStep X)
    (e : i.IterationBelow ≃o S.TwoStep),
    Nonempty X ∧ S.IsDirectedClosed (succ (max k.supHeights #k.IterationUpTo)) ∧
      (∀ m, (e m).1 = k.iterationUpToIso (projectionBelow h m)) ∧ #X ≤ #i.IterationBelow := by
  let e := k.iterationUpToIso
  let a := isClosed (F := F) (.Iic k)
  have l := Iic_subset_Iio.mpr h
  -- We read the tail along the isomorphism e of W_k with P_k ∗ Q̇_k.
  refine ⟨_, (F.iteration.tail (P := PUnit.{u+1}) (Iio i \ Iic k) a).initial ⟨projectionOfIso e,
      e.symm, e.symm.monotone, e.apply_symm_apply, fun p ↦ (e.symm_apply_apply p).ge⟩,
    (tailIso a l).trans {
      toEquiv := e.toEquiv.prodCongr (.refl _)
      map_rel_iff' := and_congr e.le_iff_le (iff_of_eq (congrArg
        ((F.iteration.tail (Iio i \ Iic k) a).le · _ _) (e.symm_apply_apply _))) }, ⟨nil _ _⟩,
    (tail_directedClosed (.Iic k) fun j hj ↦ ?_).initial _, fun _ ↦ rfl, ?_⟩
  · have hj : k < j := not_le.mp hj.2
    exact succ_le_of_lt (max_lt (supHeights_lt_b hj)
      (card_iterationUpTo_lt (prep_b_inaccessible ⊥) (supHeights_lt_b hj)))
  exact mk_le_of_injective (f := fun x ↦ (tailIso a l).symm (⊤, x)) fun _ _ h ↦
    (Prod.mk.inj ((tailIso a l).symm.injective h)).2

/-- If i ≤ j, then W_j is a projection of Y × W_i, for some partial ordering Y of the ground model
which is <ν_i-directed closed. If we go from Y × W_i to W_j, and then to W_i, we find the second
coordinate. -/
theorem tail (h : i ≤ j) : ∃ (Y : Type u) (_ : Preorder Y)
    (Z : CoveredIteration Y i.IterationUpTo j.IterationUpTo), Z.restrict = projection h ∧
      BV.DirectedClosed i.supHeights Y :=
  have c := tail_directedClosed (B := Iic j) (.Iic i)
    fun _ hk ↦ (supHeights_lt_b (not_le.mp hk.2)).le
  ⟨_, _, cover _ (Iic_subset_Iic.mpr h) (c.refines ((i.prep ⊥).high.aleph0_lt.trans
    (prep_lt_sup _)).le), rfl, c.fixed⟩

/-! ### W_i as seen from its eligible cardinal

Let i = (t,d). The places before t are the indices which belong to smaller eligible cardinals. We
cut W_i there. What comes after them is forced to be <t-directed closed, because t < b_j for every
index j which belongs to t. It remains to code the conditions at the places before t by bounded sets
of ordinals below t. We enumerate the conditions of Q̇_j by the ordinals from ν_j on, and in this
way every pair of an index j and a condition of Q̇_j gets a name. Different pairs have different
names, because Q̇_j has fewer than b_k conditions if k comes after j. A condition of the iteration
is coded by the set of the names of its non-trivial values. If j belongs to a cardinal below t, then
Q̇_j has fewer than t conditions. So the names are smaller than t, and since there are fewer than t
of them and t is regular, they have a bound below t.
-/

/-- The name of the pair of an index j and a condition of Q̇_j. -/
def nameAt (x : Σ j, (F.iteration.Q j).Condition) : Ordinal.{u} :=
  x.1.supHeights.ord + Ordinal.typein WellOrderingRel x.2

/-- If c > ν_j is an inaccessible cardinal, then the names of the conditions of Q̇_j are less than
c. -/
theorem nameAt_lt {c : Cardinal.{u}} (big : c.IsInaccessible) (h : j.supHeights < c) (x) :
    nameAt ⟨j, x⟩ < c.ord := by
  rw [lt_ord, nameAt, Ordinal.card_add, card_ord]
  exact add_lt_of_lt big.aleph0_lt.le h ((Ordinal.card_typein _).trans_lt
    ((mk_subtype_le _).trans_lt (j.card_forcing_lt big h)))

/-- Different pairs have different names. -/
theorem nameAt_injective : Function.Injective (nameAt (F := F)) := by
  have lt {x y : Σ j, (F.iteration.Q j).Condition} (h : x.1 < y.1) : nameAt x < nameAt y :=
    (nameAt_lt (prep_b_inaccessible ⊥) (supHeights_lt_b h) x.2).trans_le ((ord_le_ord.mpr
      ((y.1.prep ⊥).b_lt.trans (prep_lt_sup _)).le).trans le_self_add)
  rintro ⟨i, x⟩ ⟨j, y⟩ h
  obtain rfl : i = j := le_antisymm (le_of_not_gt fun l ↦ (lt l).ne' h)
    (le_of_not_gt fun l ↦ (lt l).ne h)
  exact congrArg _ (Ordinal.typein_injective _ (add_left_cancel h))

/-- The code of a condition at the places before t is a bounded set of ordinals below t. -/
theorem code_bounded (p : F.iteration.On PUnit.{u+1} {j | j.t < i.t}) :
    ∃ a < i.t.ord, ∀ y ∈ code nameAt p.2.val, y < a := by
  have big := i.live.large
  let S := {j // p.2.val j ≠ (F.iteration.Q j).largest}
  let f (j : S) : Ordinal.{u} := succ (nameAt ⟨j.val, p.2.val j.val⟩)
  have few : #S < i.t.ord.cof := ((mk_subtype_mono fun j n ↦ ⟨n, p.2.property.2 j n⟩).trans_lt
    (p.2.property.1 _ i.live)).trans_eq big.isRegular.cof_ord.symm
  have lt (j : S) : f j < i.t.ord := (isSuccLimit_ord big.aleph0_lt.le).succ_lt (nameAt_lt big
    (supHeights_lt_of_isEligible i.live (p.2.property.2 j.val j.property)) _)
  refine ⟨⨆ j, f j, Ordinal.iSup_lt_of_lt_cof few lt, ?_⟩
  rintro _ ⟨j, rfl⟩
  exact (lt_succ (nameAt ⟨j.val, p.2.val j.val⟩)).trans_le (Ordinal.le_iSup f j)

/-- The indices which belong to cardinals below c form an initial segment. -/
theorem isLowerSet_before (c : Cardinal.{u}) : IsLowerSet {j : SmallIndex F | j.t < c} :=
  fun _ _ h l ↦ (t_mono h).trans_lt l

/-- Let i = (t,d). The places before t come before i. -/
theorem before_subset_Iic : {j | j.t < i.t} ⊆ Iic i := fun _ h ↦ (lt_iff.mpr (.inl h)).le

/-- Let k = (s,e) and i = (t,d), where s < t. Then all indices up to k are places before t. -/
theorem Iic_subset_before (h : k.t < i.t) : Iic k ⊆ {j | j.t < i.t} :=
  fun _ l ↦ (t_mono l).trans_lt h

variable (i) in
/-- Let i = (t,d). At the cardinal t, the partial ordering W_i is given by the iteration at the
places before t and by the tail. -/
def siteOf : OneStep.PosetAt i.t where
  R := F.iteration.On PUnit.{u+1} {j | j.t < i.t}
  code p := code nameAt p.2.val
  inj _ _ e := Prod.ext rfl (Subtype.ext (code_injective nameAt_injective e))
  low := code_bounded
  X := _
  V := F.iteration.tail (Iic i \ {j | j.t < i.t}) (isClosed (isLowerSet_before _))
  tail := tail_directedClosed (isLowerSet_before _) fun j hj ↦ (not_lt.mp hj.2).trans j.t_lt_b.le

variable (i) in
/-- This is W_i. -/
def isoOf : i.IterationUpTo ≃o i.siteOf.V.TwoStep :=
  tailIso (isClosed (isLowerSet_before _)) before_subset_Iic

/-- If k = (s,e) and s < t, then the iteration at the places before t projects to W_k. -/
def rootProjection (h : k.t < i.t) : Projection i.siteOf.R k.IterationUpTo :=
  (part (isClosed (.Iic k)) (Iic_subset_before h)).take

/-- Its image is dense. -/
theorem rootProjection_onto (h : k.t < i.t) : (rootProjection h).HasDenseImage :=
  (part (isClosed (.Iic k)) (Iic_subset_before h)).onto

/-- This agrees with the projection from W_i to W_k. -/
theorem rootProjection_isoOf (h : k.t < i.t) (l : k ≤ i) (x) :
    rootProjection h (i.isoOf x).1 = projection l x :=
  restrict_restrict (Iic_subset_before h) x

/-- Let i = (t,d) and j = (r,e), where t < r. The iteration at the places before r projects to W_i,
and a condition at the places before t can be regarded as a condition at the places before r with
the same code. -/
def projectsToEarlier (h : i.t < j.t) : OneStep.ProjectsToEarlier i.siteOf j.siteOf where
  π := (rootProjection h).comp (projectionOfIso i.isoOf)
  pad p := p.restrict _
  same p := congrArg (code nameAt)
    (restrict_values (before_subset_Iic.trans (Iic_subset_before h)) p)
  below u := ((part (isClosed (isLowerSet_before i.t))
    (before_subset_Iic.trans (Iic_subset_before h))).above u).trans_eq
      (congrArg (On.restrict · _) (restrict_restrict before_subset_Iic u).symm)

/-- This agrees with the projection from W_j to W_i. -/
theorem projectsToEarlier_isoOf (h : i.t < j.t) (l : i ≤ j) (x) :
    (projectsToEarlier h).π (j.isoOf x).1 = i.isoOf (projection l x) :=
  congrArg i.isoOf (rootProjection_isoOf h l x)

end SmallIndex

end TreeProperty.GlobalIteration
