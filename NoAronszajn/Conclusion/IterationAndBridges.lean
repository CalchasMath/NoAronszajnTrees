module

public import NoAronszajn.Conclusion.AnOlderIndex
public import NoAronszajn.Conclusion.BridgeCriterion
public import NoAronszajn.GlobalIteration.TheIteration
public import NoAronszajn.GoodCardinals.GoodPairsAtAnIndex
public import NoAronszajn.TerminalForcing.PlacesForRuns

/-!
# The global iteration and its bridges

What does the terminal forcing need from the rest of the proof? The answer has been given in
TerminalForcing/PlacesForRuns: a system of bases which has places for all runs, and a first
condition over one of the bases. In this chapter we provide both. The bases are the completions B_i
of the initial segments W_i of the global iteration (GlobalIteration/TheIteration). The difficult
theorems have been proved in the part GoodCardinals and in Conclusion/AnOlderIndex. They are
statements about one index, or about two of them. What remains is to see that everything fits
together.

Let us recall the notation. An index is a pair i = (t,d), where t is an eligible cardinal and d < t
is an uncountable cardinal. To i there belong the inaccessible cardinal θ_i > t and, above it, the
heights of i. The first d heights form a row. After them there are ω more heights ξ_i(0) < ξ_i(1) <
…, which we call the last ones, and a_i = ξ_i(2), the length of the base B_i, is the third of these.
Let ν_i be the supremum of all heights. We force with W_i = P_i ∗ Q̇_i, where P_i is the iteration
below the index i.

**The idea.** Let us go through the requirements on a place for the runs of length d at t. The first
one is about the form of W_i, and it has been settled in GlobalIteration/TheIteration. The second
one is about inverse limits in V^{W_i}. The heights in the row form a sequence of order type d. By
the results of the preceding parts this is a good sequence in V^{W_i}: neighbours form good pairs,
and all suprema are good singular cardinals. The next cardinal is a_i (`isGoodSequence`). Therefore
the inverse limits which occur in a run of length d at t are good up to a_i.

The third requirement is the demanding one. Let k be an index which belongs to a smaller eligible
cardinal, so that all its cardinals are smaller than t. We need an extension A of B_i which is
absorbing between a_k and a_i: every small centered extension of A which is good up to a_k has to be
good up to a_i. What stands in the way is that nothing in W_i takes care of the cardinals between
ν_k and θ_i. So we put one more Mitchell-type forcing beside Q̇_i, namely M(β,ν_k⁺,θ_i), where the
width β is the width at one of the last heights of k. We call it the bridge from k to i. Now force
with P_i ∗ (Q̇_i × M(β,ν_k⁺,θ_i)). In the extension every regular cardinal c with a_k < c ≤ a_i is
taken care of. The last heights of k are still there, and neighbours still form good pairs
(`isGoodPair_bridge_old`). The cardinal ν_k is a good singular cardinal (`isGoodSingular_bridge`),
and this settles ν_k⁺. All cardinals between ν_k⁺ and θ_i are collapsed, and (ν_k⁺,θ_i) is a good
pair (`isGoodPair_bridge`). Finally θ_i forms a good pair with the smallest height of i, and above
this height we can go back to V^{W_i}, because the bridge has at most θ_i many conditions
(`isGoodBetween_above`).

A first condition is easy to find. Let i be any index. Beside W_i we force with finite conditions,
in order to make θ_i countable. Since W_i collapses all cardinals between θ_i and the smallest
height ξ₀ of i, all ordinals below ξ₀ become countable. So nothing has to be shown for the cardinals
up to ξ₀, and above ξ₀ we go back to V^{W_i} as before.

The upshot is contained in two theorems, `hasPlacesForRuns` and `isAdmissible_first`. Together with
the theorem on the terminal forcing they give the main theorem in Conclusion/MainTheorem.

## Main definitions

* `GlobalIteration.SmallIndex.WithForcing`: P_i ∗ (Q̇_i × Ṙ), for one more Mitchell-type forcing Ṙ.
* `GlobalIteration.SmallIndex.WithBridge`: the same for a bridge.
* `GlobalIteration.SmallIndex.siteAt`: the place for the runs of length d at t, for i = (t,d).

## Main results

* `GlobalIteration.SmallIndex.isGoodSequence`: the heights in the row form a good sequence in
  V^{W_i}.
* `GlobalIteration.SmallIndex.isGoodBetween_above`: goodness between θ_i and a_i, if one more
  forcing stands beside Q̇_i.
* `GlobalIteration.SmallIndex.bridge_absorbs`,
  `GlobalIteration.SmallIndex.exists_absorbingExtension`: a bridge from k to i gives an absorbing
  extension.
* `GlobalIteration.SmallIndex.hasPlacesForRuns`: there are places for all runs.
* `GlobalIteration.SmallIndex.isAdmissible_first`: over every index there is a condition of the
  terminal forcing.
-/

@[expose] public section

universe u
noncomputable section

namespace TreeProperty.GlobalIteration.SmallIndex
open Cardinal Set Order TauCeti.Forcing OneStep PartialMemory PartialMemory.IndexData Posets
open TerminalForcing
open scoped Classical
open Centering (IsGoodPair)
variable {T : Cardinal.{u}} {F : Parameters T}

/-! ### The extension by W_i

We fix an index i. Let B_i be the completion of W_i. In this section and in the next one we collect
what is known about V^{B_i}. The theorems have been proved in the part GoodCardinals for the forcing
at one index over an arbitrary small partial ordering P. What we have to do is to put P = P_i.
-/

section
variable (i : SmallIndex F)

/-- The prepared cardinals of an index have the properties in `HasLargeCardinals`, where χ is T. -/
theorem hasLargeCardinals : i.indexData.HasLargeCardinals T :=
  ⟨F.big, prep_lt, prep_measures⟩

/-- The complete Boolean algebra B_i, the completion of W_i. -/
abbrev CompletionUpTo := RegularCompletion i.IterationUpTo

/-- B_i, regarded as the completion of P_i ∗ Q̇_i. -/
def alg : CompletionMap i.name.TwoStep i.CompletionUpTo :=
  congrCompletion i.iterationUpToIso.symm regularCompletionMap

/-- In V^{B_i} every height and its predecessor form a good pair. -/
theorem isGoodPair_height (p : i.Height) :
    IsGoodPair i.CompletionUpTo (i.indexData.pred p) (i.prep p).ξ :=
  isGoodPair i.hasLargeCardinals i.prior_lt_a i.alg p

/-- All prepared cardinals of i remain regular in V^{B_i}. -/
theorem isRegular_prep (p : i.Place) :
    PreservesRegular i.CompletionUpTo (i.prep p).ξ :=
  isRegular i.hasLargeCardinals i.prior_lt_a i.alg p

/-- Let p be a limit of places, and let μ be the supremum of the prepared cardinals before p. Then μ
is a good singular cardinal in V^{B_i}. -/
theorem isGoodSingular_supBefore {p : i.Height} (h : IsSuccPrelimit (p : i.Place)) :
    IsGoodSingular i.CompletionUpTo (i.indexData.supBefore p) :=
  have cof := cof_supBefore_lt (N := i.indexData) h
  isGoodSingular i.hasLargeCardinals i.prior_lt_a i.prior_lt_b (isLimitOfHeights_supBefore h)
    (ne_bot_of_gt cof.2) cof.1 i.alg

/-! ### The good sequence of an index

Let i = (t,d). The heights in the row form a sequence of order type d. This is a good sequence in
V^{B_i}: successive members form good pairs, suprema are good singular cardinals, and in V^{B_i}
there are few subsets of the supremum of the whole sequence. The next cardinal is a_i.
-/

/-- Two successive ones of the last heights form a good pair. -/
theorem isGoodPair_last (n : ℕ) :
    IsGoodPair i.CompletionUpTo (i.prep (i.last n)).ξ (i.prep (i.last (n+1))).ξ :=
  pred_of_covBy (N := i.indexData) (last_covBy_last n) ▸ i.isGoodPair_height (i.last (n+1))

/-- The successor of the supremum of the heights in the row is smaller than each of the last
heights. -/
theorem succ_sup_lt (n : ℕ) : succ i.sup < (i.prep (i.last n)).ξ :=
  (pred_of_limit (N := i.indexData) isSuccPrelimit_last).symm.trans_lt
    ((i.indexData.pred_lt _).trans_le
      (i.indexData.ξ_mono (not_lt.mp fun l ↦ Nat.not_lt_zero _ (last_lt_iff.mp l))))

/-- The number of the heights in the row is smaller than each of them, since it is smaller than t.
-/
theorem card_row_lt (a : i.Row) : #i.Row < #(i.sizeSet a) :=
  ((mk_ord_toType _).trans_lt i.d_lt).trans (t_lt_card_sizeSet a)

/-- The heights in the row form a good sequence in V^{B_i}, with a_i as the next cardinal. -/
theorem isGoodSequence : IsGoodSequence i.CompletionUpTo i.sizeSet i.sup i.length where
  strict _ _ := card_sizeSet_strict
  few := i.card_row_lt
  below := card_sizeSet_lt
  many _ := exists_lt_card_sizeSet
  row a b h := by
    rw [mk_ord_toType, mk_ord_toType]
    exact pred_of_covBy (N := i.indexData) (row_covBy_row h) ▸ i.isGoodPair_height (i.row b)
  reset b h := by
    rw [iSup_row h, mk_ord_toType]
    exact pred_of_limit (N := i.indexData) (isSuccPrelimit_row h) ▸ i.isGoodPair_height (i.row b)
  cut b h := iSup_row h ▸ i.isGoodSingular_supBefore (isSuccPrelimit_row h)
  final := i.isGoodSingular_supBefore isSuccPrelimit_last
  top d l u := by
    -- Between μ⁺ and a_i there are the first two of the last heights.
    rcases le_or_gt d (i.prep (i.last 0)).ξ with h | h
    · exact ⟨_, _, le_rfl, l, h, pred_of_limit (N := i.indexData) isSuccPrelimit_last ▸
        i.isGoodPair_height (i.last 0)⟩
    rcases le_or_gt d (i.prep (i.last 1)).ξ with h' | h'
    · exact ⟨_, _, (i.succ_sup_lt 0).le, h, h', i.isGoodPair_last 0⟩
    exact ⟨_, _, (i.succ_sup_lt 1).le, h', u, i.isGoodPair_last 1⟩
  powers I small := few_subsets i.prior_lt_a i.measurable i.alg (i.prep (i.last 2)).high
    (i.indexData.ξ_strictMono (last_lt_iff.mpr two_pos)) (fun p h ↦ i.indexData.ξ_strictMono
      ((le_last_one h).trans_lt (last_lt_iff.mpr one_lt_two)))
    (small.trans_lt ((lt_succ _).trans (i.succ_sup_lt 0)))

/-- There is a smallest height, the first one in the row. -/
theorem exists_isMin_row : ∃ a : i.Row, IsMin a :=
  let ⟨a, _, least⟩ := wellFounded_lt.has_min (Set.univ : Set i.Row) Set.univ_nonempty
  ⟨a, fun b _ ↦ le_of_not_gt (least b trivial)⟩

/-- Let ξ₀ be the smallest height of i. The conclusion says the following. Let C be an extension of
B_i, and suppose that the quotient C/B_i has a dense set with fewer than ξ₀ elements. Then C is good
between ξ₀ and a_i, in the sense of Conclusion/BridgeCriterion. -/
theorem smallExtensionsAreGood {a : i.Row} (h : IsMin a) :
    Absorption.SmallExtensionsAreGood i.CompletionUpTo (i.prep (i.row a)).ξ i.length := by
  rw [← mk_ord_toType (i.prep (i.row a)).ξ]
  exact Absorption.smallExtensionsAreGood_of_isGoodSequence i.isGoodSequence h
    ((i.prep _).high.aleph0_lt.trans_eq (mk_ord_toType _).symm)

end

/-! ### One more Mitchell-type forcing at an index

Let i be an index, and let Ṙ be a forcing M(β,τ,θ_i) which is defined over P_i. Its Cohen part may
be defined over a projection V of P_i. We perform Ṙ beside Q̇_i, in other words, we force with P_i ∗
(Q̇_i × Ṙ). In this section we do not say where β and τ come from. The results will be applied to
the bridges.

Let A be the completion of P_i ∗ (Q̇_i × Ṙ). We know that θ_i is preserved in V^A, and that (θ_i,ξ₀)
is a good pair, where ξ₀ is the smallest height of i. Moreover, A is an extension of B_i, and the
conditions of Ṙ form a dense set for the quotient A/B_i. So whatever is true in all small extensions
of V^{B_i} can be used in V^A.
-/

section
variable {i : SmallIndex F} {V : Type u} [Preorder V] {β τ : Cardinal.{u}}
    {π : Projection (i.indexData.Before i.IterationBelow ⊥) V}
    (r : MitchellParameters π β τ i.indexData.θ)

/-- The partial ordering P_i ∗ (Q̇_i × Ṙ). -/
abbrev WithForcing := (i.name.prodName (besideForcing r)).TwoStep

/-- The projection from P_i ∗ (Q̇_i × Ṙ) to W_i which forgets Ṙ. -/
def forgetForcing : Projection (WithForcing r) i.IterationUpTo :=
  (i.name.forget _).comp (projectionOfIso i.iterationUpToIso.symm)

/-- The image of this projection is dense. -/
theorem forgetForcing_onto : (forgetForcing r).HasDenseImage :=
  fun d ↦ ⟨((i.iterationUpToIso d).1, ((i.iterationUpToIso d).2, r.largest)),
    (i.iterationUpToIso.symm_apply_apply d).le⟩

/-- The complete embedding of B_i in the completion of P_i ∗ (Q̇_i × Ṙ) which is induced by this
projection. -/
def embedding : CompleteLatticeHom i.CompletionUpTo (RegularCompletion (WithForcing r)) :=
  BV.inducedHom (forgetForcing r) (toCompletion _) (toCompletion _)

/-- Every condition of P_i ∗ (Q̇_i × Ṙ) is determined by its projection to W_i and by its coordinate
in Ṙ. -/
theorem isGeneratedBy_forgetForcing : IsGeneratedBy (forgetForcing r) (fun y : r.Condition ↦
    (show WithForcing r from (⊤, (i.indexData.forcing.largest, y)))) := fun s ↦ by
  obtain ⟨y, a, b⟩ := isGeneratedBy_forget _ (besideForcing r)
    (i.indexData.name_le_largest _ i.prior_lt_a) s
  exact ⟨y, a, fun s' l m ↦ b s' l (i.iterationUpToIso.symm.le_iff_le.mp m)⟩

/-- The conditions of Ṙ form a dense set for the quotient of the completion of P_i ∗ (Q̇_i × Ṙ) by
B_i. Note that there are at most θ_i of them. -/
theorem isDenseOver_embedding :
    StageMaps.IsDenseOver (embedding r) (fun y : r.Condition ↦
      toCompletion (WithForcing r) (⊤, (i.indexData.forcing.largest, y))) :=
  isDenseOver_of_isGeneratedBy (isGeneratedBy_forgetForcing r)

/-- Let A be the completion of P_i ∗ (Q̇_i × Ṙ), and let C be an extension of A. Suppose that the
quotient C/A has a dense set with fewer than θ_i elements. Then C is good between θ_i and a_i. -/
theorem isGoodBetween_above {C I : Type u} [CompleteBooleanAlgebra C]
    (K : CompleteLatticeHom (RegularCompletion (WithForcing r)) C) (f : I → C)
    (dense : StageMaps.IsDenseOver K f) (few : #I < i.indexData.θ) :
    SmallExtensions.IsGoodBetween C i.indexData.θ i.length := by
  -- Let ξ₀ be the smallest height of i. Between θ_i and ξ₀ we use the good pair (θ_i,ξ₀) in V^A.
  -- Above ξ₀ we go back to B_i. The quotients C/A and A/B_i have dense sets with at most θ_i
  -- elements, so C/B_i has one with fewer than ξ₀ elements.
  obtain ⟨a, first⟩ := i.exists_isMin_row
  have pair := isGoodPair_beside i.hasLargeCardinals r i.prior_lt_a regularCompletionMap (i.row a)
  rw [pred_of_covBy (N := i.indexData) (bot_covBy_row first)] at pair
  have inf := (i.prep ⊥).high.aleph0_lt
  have δ : i.indexData.θ < (i.prep (i.row a)).ξ := i.indexData.ξ_strictMono (WithBot.bot_lt_coe _)
  have one := Absorption.isGoodBetween_of_isGoodPair dense few inf pair
  have two := i.smallExtensionsAreGood first (K.comp (embedding r)) _
    ((isDenseOver_embedding r).comp dense)
    (prod_small (inf.trans δ).le (r.card_condition_le.trans_lt δ) (few.trans δ))
  intro z u v reg
  rcases le_or_gt z (i.prep (i.row a)).ξ with l | l
  · exact one z u l reg
  exact two z l v reg

end

/-! ### The bridge

Now let k < i be two indices. The bridge from k to i is a forcing M(β,ν_k⁺,θ_i) over P_i. For its
Cohen part we choose a place s of the index k above the length a_k, namely the place of the height
ξ_k(4): the width β is the width which belongs to this place, and the values are names over P_k and
the preparations before s. Recall that P_i projects to W_k, and that the part of the iteration
between k and i is closed beyond the size of W_k. We have to show four things about the extension by
P_i ∗ (Q̇_i × M(β,ν_k⁺,θ_i)): what has been achieved at the last heights of k is still true, ν_k is
a good singular cardinal, (ν_k⁺,θ_i) is a good pair, and everything together gives an absorbing
extension.
-/

section
variable {i k : SmallIndex F} (h : k < i)

variable (k) in
/-- The last heights of k are strictly increasing, and ν_k is their supremum. -/
theorem last_strictMono : StrictMono fun n ↦ (k.prep (k.last n)).ξ :=
  fun _ _ l ↦ k.indexData.ξ_strictMono (last_lt_iff.mpr l)

variable (k) in
/-- So ν_k has cofinality ω. -/
theorem cof_supHeights : k.supHeights.ord.cof = ℵ₀ := cof_iSup_nat k.last_strictMono

include h in
/-- If k comes before i, then ν_k⁺ < θ_i. -/
theorem succ_supHeights_lt : succ k.supHeights < i.indexData.θ :=
  ((prep_b_inaccessible ⊥).isSuccLimit.succ_lt (supHeights_lt_b h)).trans (i.prep ⊥).b_lt

variable (k) in
/-- The place of an index k at which the bridges that begin at k have their Cohen parts. -/
abbrev bridgePlace : k.Place := k.last 4

/-- The projection from P_i to the small partial ordering over which the Cohen part of the bridge is
defined. -/
def toBridgePlace : Projection (i.indexData.Before i.IterationBelow ⊥)
    (k.indexData.Before k.IterationBelow k.bridgePlace) :=
  ((projectionOfIso (i.indexData.startIso i.IterationBelow).symm).comp (projectionBelow h)).comp
    ((projectionOfIso k.iterationUpToIso).comp (k.indexData.nameToLine _ k.prior_lt_a (.Iio _)))

/-- The cardinals of the bridge from k to i. -/
theorem bridge : MitchellParameters (toBridgePlace h) (k.prep k.bridgePlace).a (succ k.supHeights)
    i.indexData.θ :=
  have under := prep_lt_sup k.bridgePlace
  have lt := ((k.prep k.bridgePlace).below.trans under).trans (lt_succ _)
  have up := succ_supHeights_lt h
  ⟨⟨(k.prep _).base.isRegular, (i.prep ⊥).high, lt.trans up,
    (i.indexData.card_before_lt i.prior_lt_a ⊥).trans (i.prep ⊥).below,
    ((k.indexData.card_before_lt k.prior_lt_a _).trans (k.prep _).below).trans
      (under.trans ((lt_succ _).trans up))⟩,
    isRegular_succ ((k.prep _).high.aleph0_lt.trans under).le, lt, up⟩

/-- The partial ordering P_i ∗ (Q̇_i × M(β,ν_k⁺,θ_i)). -/
abbrev WithBridge := WithForcing (bridge h)

include h in
/-- The Cohen part of the bridge adds sufficiently many subsets. -/
theorem bridge_many : i.indexData.θ.IsInaccessible ∧ (k.prep k.bridgePlace).ξ ≤ i.indexData.θ :=
  ⟨(i.prep ⊥).high, ((prep_lt_sup _).trans ((lt_succ _).trans (succ_supHeights_lt h))).le⟩

/-- Everything that comes after the index k in the extension by the bridge from k to i can be
regarded as one last step after the forcing at k with θ_i many additional Cohen subsets. This step
satisfies the hypotheses of the theorems about the heights of k. -/
theorem exists_later : ∃ L : (Surroundings.withCohen k.indexData k.IterationBelow k.bridgePlace
    i.indexData.θ (bridge_many h)).Continuation k.prior_lt_a,
      Nonempty (L.iteration.Description univ (WithBridge h)) ∧ L.IsReadyAt k.supHeights T := by
  obtain ⟨X, T₀, e, ⟨x₀⟩, closed, fst, size⟩ := exists_tail h
  have sW : #k.name.TwoStep = #k.IterationUpTo := (mk_congr k.iterationUpToIso.toEquiv).symm
  have small : #i.IterationBelow < T := (i.prior_lt_b.trans (i.prep ⊥).b_lt).trans (prep_lt ⊥)
  have up := (succ_le_of_lt (supHeights_lt_b h))
  refine ⟨Surroundings.later k.prior_lt_a ((i.indexData.startIso _).symm.trans e)
    (i.name.initial (.ofIso (i.indexData.startIso _))) (bridge h)
    (fun m ↦ congrArg (k.indexData.nameToLine _ _ _) (fst _).symm) (bridge_many h) closed
    ((i.indexData.name_directedClosed _ i.prior_lt_a).initial _) (succ_le_succ (le_max_left _ _))
    up x₀ i.indexData.largest,
    ⟨(Surroundings.laterDescription ..).map (besideIso (bridge h) i.name)⟩,
    Surroundings.later_isReadyAt (big := F.big) (hs := prep_lt_sup k.bridgePlace) (hμ := le_succ _)
      (hθ := prep_lt (i := i) ⊥) (hX := size.trans_lt small)
      (hY := i.card_forcing_lt F.big supHeights_lt)
      (f₁ := sW.trans_lt (lt_succ_of_le (le_max_right _ _)))
      (f₂ := (mk_congr (i.indexData.startIso _).toEquiv).symm.trans_lt i.prior_lt_b) ..⟩

/-- In the extension by the bridge from k to i any two successive ones of the last heights of k form
a good pair. -/
theorem isGoodPair_bridge_old (n : ℕ) :
    IsGoodPair (RegularCompletion (WithBridge h)) (k.prep (k.last n)).ξ
      (k.prep (k.last (n+1))).ξ := by
  obtain ⟨L, ⟨f⟩, H⟩ := exists_later h
  have g := L.isGoodPair k.hasLargeCardinals (fun _ ↦ H.bounds.weak.mono (prep_lt_sup _).le) H.thin
    (H.small.trans_lt (prep_lt _)) H.coordinates (k.last (n+1)) (onePointPresentation _)
    .unit
    (f.completion (regularCompletionMap (P := WithBridge h)))
  exact pred_of_covBy (N := k.indexData) (last_covBy_last n) ▸ g

/-- In the extension by the bridge from k to i, the supremum ν_k of the heights of k is a good
singular cardinal. -/
theorem isGoodSingular_bridge :
    IsGoodSingular (RegularCompletion (WithBridge h)) k.supHeights := by
  obtain ⟨L, ⟨f⟩, H⟩ := exists_later h
  refine L.isGoodSingular k.hasLargeCardinals H k.prior_lt_b
    (k.cof_supHeights.trans_lt (prep_b_inaccessible ⊥).aleph0_lt) (fun w hw ↦ ?_)
    (f.completion regularCompletionMap)
  obtain ⟨n, l⟩ := exists_lt_of_lt_ciSup hw
  exact ⟨k.last n, l, prep_lt_sup _⟩

/-- In the extension by the bridge from k to i, (ν_k⁺,θ_i) is a good pair. For the partial ordering
P_i, over which the bridge is defined, factors at the heights ξ_k(n) for n ≥ 4. -/
theorem isGoodPair_bridge :
    IsGoodPair (RegularCompletion (WithBridge h)) (succ k.supHeights) i.indexData.θ := by
  let ξ (n : ℕ) := (k.prep (k.last n)).ξ
  have below (n) : ξ n < k.supHeights := prep_lt_sup _
  refine isGoodPair_start i.hasLargeCardinals (bridge h) i.prior_lt_a regularCompletionMap
    i.prior_lt_b (succ_le_of_lt (supHeights_lt_b h)) (𝔟 := {
      set := {b | ∃ n ≥ 4, b = ξ n}
      high := fun _ ⟨n, _, e⟩ ↦ e ▸ (k.prep _).high
      le := fun _ ⟨n, _, e⟩ ↦ e ▸ (below n).le.trans (le_succ _)
      cuts := .inr ⟨_, rfl, k.cof_supHeights.trans_lt ((k.prep _).high.aleph0_lt.trans (below 0)),
        fun ν hν ↦
          let ⟨n, hn⟩ := exists_lt_of_lt_ciSup hν
          ⟨ξ (n+4), ⟨n+4, by omega, rfl⟩, hn.trans (k.last_strictMono (by omega)),
            (below _).le⟩⟩ }) ?_
  rintro _ ⟨n, four, rfl⟩
  obtain ⟨X, T₀, e, -, closed, fst, _⟩ := exists_tail h
  exact baseAt_of_tail k.prior_lt_a k.measurable (s := k.bridgePlace) (i := (k.last n : k.Place))
    (not_lt.mp fun l ↦ four.not_gt (last_lt_iff.mp l)) ((i.indexData.startIso _).symm.trans e)
    closed ((below n).le.trans ((le_max_left _ _).trans (le_succ _)))

/-- The completion of P_i ∗ (Q̇_i × M(β,ν_k⁺,θ_i)) is absorbing between a_k and a_i: every small
centered extension C which is good up to a_k is good up to a_i. -/
theorem bridge_absorbs :
    Absorbs (RegularCompletion (WithBridge h)) k.length i.length := by
  rintro C _ _ ⟨⟨X, A, tags, rfl⟩, I, f, card, dense⟩ low
  have unc := (k.prep (k.last 2)).high.aleph0_lt
  have short : #I < k.supHeights := card.trans_lt (prep_lt_sup _)
  have up := succ_supHeights_lt h
  -- Suppose first that a_k < d ≤ ν_k⁺. Here we use the last heights of k and the fact that ν_k is a
  -- good singular cardinal.
  have old := Absorption.goodnessContinues k.last_strictMono 2 unc (isGoodPair_bridge_old h)
    (isGoodSingular_bridge h) A tags f dense short low
  -- Next, suppose that ν_k⁺ < d ≤ θ_i. Then we use the good pair (ν_k⁺,θ_i).
  have new := Absorption.isGoodBetween_of_isGoodPair dense (short.trans (lt_succ _))
    ((unc.trans (prep_lt_sup _)).trans (lt_succ _)) (isGoodPair_bridge h)
  -- Finally, suppose that θ_i < d ≤ a_i. This case has been treated in `isGoodBetween_above`.
  have above := isGoodBetween_above (bridge h) A.hom f dense
    ((short.trans (lt_succ _)).trans up)
  intro z v reg
  rcases le_or_gt z (succ k.supHeights) with l | l
  · exact old z l reg
  rcases le_or_gt z i.indexData.θ with g | g
  · exact new z l g reg
  exact above z g v reg

omit h in
/-- Let N be a projection of the product of W_k with a partial ordering of the ground model which is
closed for sequences of length less than ξ_k(3). Then N adds no new sequences of length less than
ξ_k(3) to V^{W_k}. The reason is that W_k factors at this height. -/
theorem addsNoSequences_of_cover {Y N : Type u} [Preorder Y] [Preorder N]
    (Z : CoveredIteration Y k.IterationUpTo N) (cl : IsLtClosed.{u, u} (k.prep (k.last 3)).ξ Y) :
    AddsNoSequences Z.restrict (k.prep (k.last 3)).ξ :=
  Z.addsNoSequences cl ((factorsBeside k.hasLargeCardinals k.prior_lt_a (k.last 3 : k.Place)
    (k.indexData.unit_chainCondition _)).down (projectionOfIso k.iterationUpToIso.symm)
      (iso_onto _))

include h in
/-- The bridge from k to i gives an absorbing extension of B_i, for the cardinals a_k and a_i: it
adds no new subsets of a_k, and there is a dense set for the quotient which has at most θ_i
elements, and so at most as many as any height of i. -/
theorem exists_absorbingExtension (a : i.Row) :
    Nonempty (AbsorbingExtension i.CompletionUpTo k.length #(i.sizeSet a) i.length) := by
  let r := bridge h
  -- The extension by the bridge is a projection of the product of W_k with two closed partial
  -- orderings: one of them presents the bridge, and the other one the iteration between k and i.
  obtain ⟨Y, _, Z, _, c⟩ := tail h.le
  let cover := CoveredIteration.trans ((coverBeside i.name (r.presentation.pull
    (projectionOfIso (i.indexData.startIso _)))).congr i.iterationUpToIso (.refl _)) Z
  have lists := addsNoSequences_of_cover cover (closed_prod
    (r.uniform_isLtClosed.mono
      (k.indexData.ξ_lt_width (last_lt_iff.mpr (Nat.lt_succ_self 3))).le)
    ((BV.closed_of_directed c).mono (prep_lt_sup _).le))
  exact ⟨absorbingExtension (forgetForcing r) (forgetForcing_onto r) Z.restrict
    (fun I X l ↦ lists I X (l.trans_le (succ_le_of_lt (k.last_strictMono (Nat.lt_succ_self 2))))) _
      (r.card_condition_le.trans ((i.indexData.ξ_mono bot_le).trans (mk_ord_toType _).ge))
        (isGeneratedBy_forgetForcing r) (bridge_absorbs h)⟩

end

/-! ### Places for the runs

It is time to collect the results. Let i = (t,d). We show that B_i is a place for a run of length d
at the cardinal t. We have seen in GlobalIteration/TheIteration that W_i has the form R ∗ Q̇, where
R is the iteration at the places before t. The sizes in the run are the heights in the row of i. As
they form a good sequence, all inverse limits along this sequence, or along a proper initial segment
of limit length, are good up to a_i. And from every index k with a_k < t we can reach i by means of
the bridge from k to i.
-/

section
open StageMaps
variable (i : SmallIndex F)

variable {i}

/-- If k comes before i, then W_i adds no new subsets of a_k to V^{W_k}. -/
theorem addsNoSubsets {k : SmallIndex F} (h : k < i) (le : k.length ≤ i.length) :
    AddsNoSubsets ((bases F).toLonger (i := k) (j := i) le) (Idx k.length) := by
  obtain ⟨Y, _, Z, e, c⟩ := tail h.le
  exact addsNoSubsets_of_projection _ _ (e ▸ addsNoSequences_of_cover Z
    ((BV.closed_of_directed c).mono (prep_lt_sup _).le))
      ((mk_ord_toType _).trans_lt (k.last_strictMono (Nat.lt_succ_self 2)))

/-- Let i = (t,d). At the cardinal t a run of length d over the bases can take place. -/
@[reducible] def siteAt (i : SmallIndex F) : AllowsRun (bases F) T i.d i.t where
  i := i
  V := i.sizeSet
  E := Idx i.sup
  inaccessible := i.live.large
  start_lt := i.d_lt
  lt_length := i.t_lt_length
  mk_V_le a := (card_sizeSet_lt a).le.trans_eq (mk_ord_toType _).symm
  grows := StrictMono.monotone fun _ _ ↦ card_sizeSet_strict
  lt_mk_V := t_lt_card_sizeSet
  mk_V_inaccessible a := (mk_ord_toType (i.prep (i.row a)).ξ).symm ▸ (i.prep _).high
  mk_E_lt := (mk_ord_toType _).trans_lt ((lt_succ _).trans (i.succ_sup_lt 2))
  preserves_length := i.isRegular_prep _
  few_subsets I h := i.isGoodSequence.powers I (h.trans_eq (mk_ord_toType _))
  reads (k : SmallIndex F) h := addsNoSubsets (lt_iff.mpr (.inl (k.t_lt_length.trans h))) _
  absorbing (k : SmallIndex F) h :=
    exists_absorbingExtension (lt_iff.mpr (.inl (k.t_lt_length.trans h)))
  limits _ l := i.isGoodSequence.crosses ((mk_ord_toType _).trans_lt i.d_lt) l
  final := i.isGoodSequence.final_crosses
  place := i.siteOf
  width := (mk_congr i.isoOf.toEquiv).symm.trans_lt (card_iterationUpTo_lt F.big supHeights_lt)
  completion := congrCompletion i.isoOf.symm regularCompletionMap
  seen (k : SmallIndex F) h a ne := by
    -- Below a there is a condition w of W_k. Since the image of R in W_k is dense, some x in R is
    -- projected below w. Then all conditions (x,g) lie below the image of a.
    have h' := k.t_lt_length.trans h
    have l : k ≤ i := (lt_iff.mpr (.inl h')).le
    obtain ⟨w, hw⟩ := regularCompletionMap.exists_le' a ne
    obtain ⟨x, hx⟩ := rootProjection_onto h' w
    refine ⟨x, fun g ↦ (le_toLonger_iff l a _).mpr ((regularCompletionMap.monotone' ?_).trans hw)⟩
    have e := rootProjection_isoOf h' l (i.isoOf.symm (show i.siteOf.V.TwoStep from (x, g)))
    rw [OrderIso.apply_symm_apply] at e
    exact e.symm.trans_le hx

/-- Let i and j be indices, and let the eligible cardinal of i be smaller than that of j. Then the
place at j comes after the place at i. -/
theorem siteAt_linked {j : SmallIndex F} (h : i.t < j.t) : (siteAt i).Linked (siteAt j) := by
  have l : i ≤ j := (lt_iff.mpr (.inl h)).le
  refine ⟨projectsToEarlier h, length_strictMono.monotone l, fun a ↦
    completion_ext regularCompletionMap fun x ↦ (le_toLonger_iff l a x).trans ?_⟩
  have e := projected_below (projectsToEarlier h).π (siteAt i).completion (siteAt j).completion a
    (j.isoOf x)
  rw [projectsToEarlier_isoOf h l] at e
  simpa [siteAt, congrCompletion] using e.symm

/-- For every regular uncountable δ < T there are places for runs of length δ at all eligible
cardinals t with δ < t < T, and the places at larger cardinals come after the places at smaller
ones. -/
theorem hasPlacesForRuns : HasPlacesForRuns (bases F) T F.IsEligible := by
  intro δ hi _ _
  choose i time key using fun t : Focus T δ F.IsEligible ↦
    exists_index t.property.2.2 t.property.1 hi
  exact ⟨fun t ↦ (siteAt (i t)).move (key t) (time t), fun t r h ↦
    (siteAt_linked ((time t).trans_lt (h.trans_eq (time r).symm))).move _ _ _ _⟩

end

/-! ### The first condition

Let i be any index. Beside W_i we force with the finite sequences of ordinals below θ_i. This makes
θ_i countable. In V^{W_i} every ordinal below the smallest height ξ₀ is an image of θ_i, and so all
these ordinals become countable. For the regular cardinals between ξ₀ and a_i we argue as before,
because there are only θ_i many finite sequences.
-/

section
variable (i : SmallIndex F)

/-- The product of W_i with the partial ordering which makes θ_i countable. -/
abbrev WithCollapse := i.IterationUpTo × FiniteSequence (Idx i.indexData.θ)

/-- The embedding of B_i in the completion of this product. -/
def collapseEmbedding : CompleteLatticeHom i.CompletionUpTo (RegularCompletion i.WithCollapse) :=
  BV.inducedHom (Projection.fst _ _) (toCompletion _) (toCompletion _)

/-- The completion of this product is an admissible algebra over B_i, for the length a_i. So it
gives us a condition of the terminal forcing. -/
theorem isAdmissible_first : IsAdmissible i.length i.collapseEmbedding := by
  obtain ⟨a, first⟩ := i.exists_isMin_row
  have pair := i.isGoodPair_height (i.row a)
  rw [pred_of_covBy (N := i.indexData) (bot_covBy_row first)] at pair
  -- The finite sequences form a dense set for the quotient, and there are fewer than ξ₀ of them.
  have dense := isDenseOver_of_isGeneratedBy (π := Projection.fst i.IterationUpTo _)
    (put := fun s : FiniteSequence (Idx i.indexData.θ) ↦ ((⊤ : i.IterationUpTo), s))
    fun p ↦ ⟨p.2, ⟨le_top, le_rfl⟩, fun _ l m ↦ ⟨m, l.2⟩⟩
  have few₀ : #(FiniteSequence (Idx i.indexData.θ)) < (i.prep (i.row a)).ξ :=
    ((mk_finiteSequence_le ((i.prep ⊥).high.aleph0_lt.le.trans_eq
      (mk_ord_toType _).symm)).trans_eq (mk_ord_toType _)).trans_lt pair.lt
  have inf := (i.prep (i.last 2)).high.aleph0_lt
  have few := few₀.trans (i.indexData.ξ_strictMono (row_lt_last a 2))
  refine { toIsSmallExtension := ⟨⟨_, .ofDenseSubset _ _ dense, few, rfl⟩, _, _, few.le, dense⟩
           aleph0_lt := inf
           isGoodUpTo := fun d le reg ↦ ?_
           preserves_length := (Centering.ofDenseSubset _ _ dense).preservesRegular inf.le few
             (i.isRegular_prep _) }
  rcases le_or_gt d (i.prep (i.row a)).ξ with l | l
  -- If d ≤ ξ₀, then every set X of size less than d is an image of θ_i, and θ_i is an image of ω.
  · exact goodVal_of_countable fun X hX ↦ ontoVal_trans (ontoVal_countable
      ((projectionOfIso OrderIso.prodComm).comp (Projection.fst _ _)) (toCompletion _))
        (rangeVal_up i.collapseEmbedding (pair.collapse X (hX.trans_le l)))
  exact i.smallExtensionsAreGood first _ _ dense few₀ d l le reg

end

end TreeProperty.GlobalIteration.SmallIndex
