module

public import NoAronszajn.SingularSuccessors.AmalgamatedBranches
public import NoAronszajn.SingularSuccessors.CofinalBranches
public import NoAronszajn.SingularSuccessors.TreesInInverseLimits
public import NoAronszajn.SingularSuccessors.UniformComparison

/-!
# The theorem on good singular cardinals

Let μ be a singular strong limit cardinal, and let W be an iteration with full support, as in
SingularSuccessors/UniformComparison. We want to show that μ is a good singular cardinal in V^W. Let
us recall what this means. Let B be the completion of W. Then trees of height μ⁺ with levels of size
at most μ have cofinal branches in inverse limits of cof μ many stages which are centered over B by
fewer than μ filters each. Here the filters have to be sufficiently complete.

**The idea.** We have defined two further partial orderings with the same conditions as W, namely F,
where all comparisons are uniform, and a middle ordering E between F and W. We suppose that F is
suitable at μ. So in V^F there are coherent choices and cofinal branches through ranked trees, by
the argument of Magidor and Shelah. The quotient of F by E is a union of at most μ linked sets, and
therefore the same is true in V^E.

Now let a tree of height μ⁺ be given in the extension by an inverse limit. By
SingularSuccessors/TreesInInverseLimits it has a cofinal branch in V^E in the opinion of a single
filter. By BooleanExtensions/CoherentChoices we obtain a cofinal branch in the extension by the
inverse limit and E together, that is, by their amalgamated product over B. Here we use the coherent
choices, for the filters of one stage at a time, and there are cof μ many stages. The quotient of E
by W adds no new sequences of length μ, and it is closed for names of descending sequences along the
cofinality of μ, as computed in V^W. So by SingularSuccessors/AmalgamatedBranches there is a branch
in the extension by the inverse limit alone.

The result is `FullSupportIteration.Division.isGoodSingular`. In GoodCardinals/SupremaOfHeights it
is applied to the forcing at one index of the global iteration.

## Main results

* `Posets.ReturnData.isGoodSingular`: if E projects to W as in the branch lemma for amalgamated
  products, and if V^E has coherent choices and cofinal branches through ranked trees, then μ is a
  good singular cardinal in V^W.
* `FullSupportIteration.Division.isGoodSingular`: if F is suitable at μ, then μ is a good singular
  cardinal in V^W.
-/

@[expose] public section

open Cardinal Set Order TauCeti.Forcing
open scoped Classical
universe u
noncomputable section

namespace TreeProperty
open Posets

/-! ### From the larger partial ordering to a good singular cardinal

Let B be the completion of W, and let E project to W with the properties in `Posets.ReturnData`. We
suppose that V^E has coherent choices, and that in V^E some rank of every ranked tree has a cofinal
branch. Let a tree in the extension by an inverse limit be given. First we find a cofinal branch in
V^E in the opinion of a single filter. Then we have a branch in the extension by the amalgamated
product of the inverse limit and E, and by the branch lemma there is one in the extension by the
inverse limit.
-/

namespace Posets.ReturnData
open Centering InverseLimits Iterations
variable {B W E : Type u} [CompleteBooleanAlgebra B] [Preorder W] [Preorder E] {μ : Cardinal.{u}}
    {π : Projection E W}

/-- Let E project to W with the properties in `Posets.ReturnData`, and suppose that V^E has coherent
choices for fewer than μ relations on μ⁺ and that there some rank has a cofinal branch. Then μ is a
good singular cardinal in V^B, where B is the completion of W. -/
theorem isGoodSingular (K : ReturnData μ π) (coh : CoherentChoicesAt E μ (succ μ))
    (ranked : SomeRankHasBranch E μ) (m : CompletionMap W B) : IsGoodSingular B μ where
  sing := K.sing
  branches _ _ _ _ _ _ _ S cof κμ sizes short := by
    have inf := K.strong.aleph0_le
    refine treesVal_eq_top (S.limit.conditionMap m) (isRegular_succ inf).aleph0_le fun p np X ↦ ?_
    obtain ⟨_, _, ⟨L⟩⟩ := exists_line_in_limit_filter S m K.onto inf cof κμ sizes ranked np X
    -- There are cof μ many groups of filters, and altogether at most μ filters.
    have groups : #(Idx μ.ord.cof) ≤ μ := (mk_ord_toType _).trans_le K.sing.le
    have size : #(Σ s, S.T s) ≤ μ := sigma_bound inf groups fun s ↦ (sizes s).le
    have complete := (S.limit_isComplete short).mono (succ_le_of_lt cof)
    have few := groups.trans_lt (lt_succ μ)
    have members (s) : #{t : Σ s, S.T s // t.1 = s} < μ :=
      (mk_le_of_surjective (f := fun t : S.T s ↦ ⟨⟨s, t⟩, rfl⟩) (by
        rintro ⟨⟨_, t⟩, rfl⟩
        exact ⟨t, rfl⟩)).trans_lt (sizes s)
    obtain ⟨u, b, bu, ⟨A⟩⟩ := S.limit.exists_amalgamatedBranch m π complete (group := Sigma.fst)
      ((mk_ord_toType _).trans_lt (lt_succ _)) few members (size.trans_lt (lt_succ μ)) K.safe coh
      (fun _ _ l ↦ K.through _ _ (l.trans (succ_lt_succ_iff.mpr K.sing))) X L
    exact (A.exists_branch (G := S.limit.centeredByFilter m) K
      (S.limit.namesHaveLowerBounds m complete) size (mk_ord_toType μ).le bu).imp fun _ h ↦ h.2

end Posets.ReturnData

/-! ### The theorem

We are given an iteration W, with its uniform ordering F and the middle ordering E, as in
SingularSuccessors/UniformComparison. The three facts about these partial orderings which were
proved there, and the properties of partial orderings which are suitable at μ, are now put together.
-/

namespace FullSupportIteration.Division
open Iterations
variable {P X B : Type u} [Preorder P] [LinearOrder X] [WellFoundedLT X] {V F' : X → Type u}
    [∀ k, Preorder (F' k)] [CompleteBooleanAlgebra B] {T : FullSupportIteration P X V}
    {e : ∀ k, InitialPart (F' k) (T.F k)} {κ μ : Cardinal.{u}}

/-- The theorem on good singular cardinals. Let μ be a singular strong limit cardinal, let W be a
full support iteration over P whose steps are divided by D, and let cof μ < κ ≤ μ. We assume the
following. Names can be corrected. There are at most μ functions on each set A i of steps. What a
step sees uniformly projects to P, and P has fewer than κ elements. The steps outside of `base` have
lower bounds in the generic filter, for fewer than κ requests over P. All sequences of length cof μ
in V^W belong to V^P. The uniform ordering factors steadily at cofinally many cardinals below μ, and
it is suitable at μ. Then μ is a good singular cardinal in V^B, where B is the completion of W. -/
theorem isGoodSingular (D : T.Division e μ.ord.cof) (rf : ∀ k, (T.R k).CanCorrectNames)
    (pieces : ∀ i, #(∀ k : D.A i, V k) ≤ μ) (root : ∀ k, Projection (F' k) P)
    (fac : ∀ k w q, root k ((e k).take (T.see k w q)) = w) (few : #P < κ)
    (bounds : ∀ k ∉ D.base, HasLowerBoundsInFilter κ ((e k).take.comp (root k)) (T.R k))
    (reads : AddsNoSequences T.toName.fst (succ μ.ord.cof))
    (steady : ∀ v < μ, ∃ a, v < a ∧ a ≤ μ ∧ D.FactorsSteadily rf a) (cof : μ.ord.cof < κ)
    (κμ : κ ≤ μ) (suit : IsSuitableAt (T.uniform e rf).toName.TwoStep μ)
    (m : CompletionMap T.toName.TwoStep B) : IsGoodSingular B μ := by
  have inf := suit.strong.aleph0_le
  have cinf := (isRegular_cof (isSuccLimit_ord inf)).aleph0_le
  have onto := D.fromUniform_onto rf
  -- The quotient of F by the middle ordering is a union of at most μ linked sets. So the coherent
  -- choices and the cofinal branches in V^F go down to the middle ordering.
  have paint := D.linkedPieces rf
  have size := D.card_pieces_le inf pieces
  -- The quotient of the middle ordering by W is closed for names of descending sequences whose
  -- length fits, and it adds no new sequences of length μ.
  have K : ReturnData μ (D.toActual rf) := {
    strong := suit.strong
    sing := suit.sing
    onto := D.toActual_onto rf
    safe := onto.safe suit.safe
    heights := fun w hw ↦ by
      obtain ⟨a, wa, aμ, H⟩ := steady w hw
      exact ⟨a, wa, aμ, (onto.comp (D.toActual_onto rf)).safe H.safe⟩
    quot := D.quotient rf cinf cof root fac few bounds reads
    through := D.addsNoSequences rf inf suit.sing steady
    short := reads.hasFewShortSequences suit.strong suit.sing (few.trans_le κμ) }
  have early := paint.disagreementsAreEarly inf size suit.safe
  exact K.isGoodSingular (suit.coherentChoices.descend onto (inf.trans (le_succ μ)) early)
    (suit.someRankHasBranch.descend onto (one_lt_aleph0.trans_le inf) early) m

end FullSupportIteration.Division

end TreeProperty
