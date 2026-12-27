module

public import NoAronszajn.Conclusion.IterationAndBridges

/-!
# The main theorem

How can one give the tree property to all regular cardinals above ω₁ at the same time? In this
chapter the proof comes to its end, but it is also the right place to begin. We explain the whole
construction, and we say in which part of the development each step is carried out; the names in
brackets are the names of these parts. What is left to do in Lean is a matter of a few lines.

We fix a Vopěnka cardinal T. The theorem `transitiveModel_of_vopenka` gives a countable transitive
model of ZFC in which no regular cardinal above ω₁ carries an Aronszajn tree. Its membership
relation is ordinary membership. The notions of the statement are in `NoAronszajn/Statement.lean`.

What do we need of the complete Boolean algebra C? It should be nontrivial and force that T
remains regular and a strong limit, and that every regular cardinal strictly between ω₁ and T
has the tree property. In the extension the rank segment V_T computes the regular cardinals
below T correctly. Any branch through a tree in V_T is a subset of that tree and belongs to V_T.
The formal proof works with Boolean values and small names closed under mixing (BooleanModels).
The quotient by any ultrafilter satisfies the required sentences. To get a transitive model,
first choose names for the values of the closed Skolem terms. We can then choose an ultrafilter
so that membership on the classes of these names is well founded. Their classes form a countable
elementary substructure. Its Mostowski collapse is the required set.

At a single cardinal we know what to do. Let τ < ξ be regular cardinals, and suppose that ξ carries
normal fine measures for all sets of size less than T. The forcing of Mitchell, in the form which
Cummings and Foreman gave to it, collapses all cardinals between τ and ξ to τ, and in the extension
the tree property holds at ξ = τ⁺ (MitchellForcing). If ν is a singular limit of such cardinals,
then the argument of Magidor and Shelah takes care of ν⁺ (SingularSuccessors). There is one thing
which we have to add. The tree property by itself is not robust: nothing tells us that it survives
if we force further. So we prove more. In place of the tree property we work with good pairs (τ,ξ)
and with good singular cardinals ν. These are statements about a complete Boolean algebra B from
which we can read off that trees have cofinal branches in all those extensions of V^B which we are
going to meet (BooleanExtensions).

So we could try to work our way up from ω₁ to T by an iteration of length T. What could go wrong?
The difficulty is T itself. An iteration which treats T many cardinals one after the other has every
opportunity to add a short cofinal sequence to T.

**The idea.** We do use such an iteration, but we do not force with it. We force with small pieces
of it. A condition of the terminal forcing, the last one of the proof, is a pair (E,a). Here a < T
is a regular cardinal, which we call the length of the condition, and E is a complete Boolean
algebra with fewer than T elements which has already done its work up to a: in V^E, every regular
cardinal d of V with d ≤ a either is at most ω₁, in the sense of V^E, or has received a cofinal
sequence of length less than d, or has become the successor of a cardinal, and then all trees of
height d with levels of size less than d have cofinal branches. (More precisely, for every such d
this is true below densely many elements of E.) The algebra of an extension may be much larger, and
its length may be much larger, but it adds no new subsets of a to V^E. So whatever E settles about
trees of height at most a is settled for good (TerminalForcing).

The main point is that T stays regular. For this we have to show that fewer than T dense sets of
conditions can be decided inside the algebra of one condition; roughly speaking, the generic filter
for this algebra knows where each of these sets is met. This algebra is found as the inverse limit
of a system of algebras. The construction is in the spirit of Prikry forcing: every step takes care
of one of the dense sets, and the homomorphism from the new algebra back to the preceding one comes
from a normal measure whose values lie in the preceding algebra. The measure is defined from an
embedding j with critical point t, which maps the algebras that belong to t to those which belong to
the larger cardinal r = j(t), and the point is that j is chosen last. The dense sets are given
first. From them we define algebras and operations for all cardinals t at the same time, and only
then do we ask Vopěnka's principle for two cardinals t < r and an embedding which respects these
operations. It is here, and only here, that we need the principle for operations about which we know
nothing. For the construction of the iteration it is enough that there are unboundedly many
inaccessible cardinals below T with Menas functions, as they are defined in LargeCardinals. In
particular these cardinals carry normal fine measures for all sets of size less than T.

We still have to say where the algebras E come from. Each of them lies over the completion of an
initial segment of the iteration. We index the iteration by pairs i = (t,d), where t < T belongs to
a certain set of inaccessible cardinals, which we call eligible, and d < t is an uncountable
cardinal. Let W_i be the iteration up to and including the index i. If t is the critical point of
the embedding j, and if the system of algebras has the length d, then all its algebras lie over the
completion of W_i. The forcing at the index i has a name over P_i, the iteration below i. It belongs
to an increasing sequence of inaccessible cardinals above t. The smallest of them is called θ_i, and
the others are the heights of i; there are d heights, and then ω more. Each of these cardinals gets
a lottery preparation, and each height ξ gets in addition a Mitchell-type forcing which makes ξ the
successor of its predecessor. Here the predecessor is the preceding cardinal of the sequence, or
else it is ν⁺, where ν is the supremum of all cardinals before ξ. The preparations are done one
after the other. The Mitchell-type forcings stand beside them, and do not see each other
(GlobalIteration).

The following is true in V^{W_i}. Every height forms a good pair with its predecessor. If a height
has no immediate predecessor, then the supremum ν of all cardinals before it is a good singular
cardinal (GoodCardinals). No cardinal has to be made indestructible in advance. The measures belong
to V, and it is the preparation of ξ which absorbs the later forcing. That this is enough is shown
in PreparedCardinals; the branch lemma of that part is the most delicate point of the construction.

One more thing is needed. Let k be an index which belongs to a smaller eligible cardinal. In order
to extend a condition over W_k to an algebra over W_i, we have to take care of the cardinals between
the heights of k and the heights of i. The solution is one more Mitchell-type forcing beside the
forcing at i, the bridge from k to i. If μ is the supremum of the heights of k, then the bridge
collapses all cardinals between μ⁺ and θ_i, and (μ⁺,θ_i) becomes a good pair (Conclusion). Finally,
the terminal forcing must have at least one condition. This is easy: over any index i we force in
addition with finite conditions and make θ_i countable. Below this first condition the ω₁ of V is
countable.

All that has been said about the iteration is put together in the preceding chapter,
Conclusion/IterationAndBridges. Readers who would like to see how the parts fit together may go on
with it, and then follow the road which they prefer: the part TerminalForcing uses nothing about the
iteration but the property `TerminalForcing.HasPlacesForRuns`, and the other parts lead to this
property.

## Main results

* `wellFoundedModel_of_vopenka` gives a countable model with externally well-founded membership.
* `transitiveModel_of_vopenka` takes its collapse.
* `noAronszajnTrees_of_vopenka` gives the original comparison statement.
-/

@[expose] public section

universe u
noncomputable section

namespace TreeProperty

/-! ### From Vopěnka's principle to the model

We use the principle at three places. First it provides the cardinals of the iteration, an
increasing sequence of length T of cardinals with Menas functions (`exists_parameters`). Then it
gives an eligible cardinal, so that there is an index. And finally it provides the embeddings of the
terminal forcing. The theorem is a combination of three others: the completions of the initial
segments of the iteration have places for all runs (`GlobalIteration.SmallIndex.hasPlacesForRuns`),
there is a first condition (`GlobalIteration.SmallIndex.isAdmissible_first`), and from these data
the terminal forcing gives a model (`TerminalForcing.HasPlacesForRuns.exists_model`).
-/
open Cardinal Set Order TauCeti.Forcing GlobalIteration

/-- The countable well-founded model on a small type. -/
theorem wellFoundedModel_of_vopenka {T : Cardinal.{u}} (v : NoAronszajn.IsVopenka T) :
    ∃ (M : Type) (E : M → M → Prop), Countable M ∧ WellFounded E ∧
      NoAronszajn.ZFC E ∧ NoAronszajn.NoAronszajnTreesAboveOmega1 E := by
  -- We choose the cardinals of the iteration. There is an eligible cardinal t. It is inaccessible,
  -- so t > ω₁, and (t,ω₁) is an index i.
  obtain ⟨F⟩ := exists_parameters v
  have closed := F.holdsAtClosurePoints_isEligible
  obtain ⟨t, live⟩ := closed.exists_cardinal v
  obtain ⟨i, _⟩ := SmallIndex.exists_index live
    (live.large.isSuccLimit.succ_lt live.large.aleph0_lt) (lt_succ ℵ₀)
  -- There are places for all runs, and over i there is a condition of the terminal forcing. (Its
  -- algebra is not trivial, since the image of a condition is never 0.) So the theorem on the
  -- terminal forcing gives the model.
  have _ : Nontrivial (RegularCompletion i.WithCollapse) :=
    ⟨⟨regularCompletionMap (⊤, ⟨[]⟩), ⊥, regularCompletionMap.ne_bot' _⟩⟩
  exact SmallIndex.hasPlacesForRuns.exists_model (SmallIndex.numericalAssumptions_bases F) v closed
    i.isAdmissible_first

/-- If there is a Vopěnka cardinal, then there is a countable transitive set in which ZFC holds
and no regular cardinal above ω₁ carries an Aronszajn tree. -/
theorem transitiveModel_of_vopenka {T : Cardinal.{u}} (v : NoAronszajn.IsVopenka T) :
    ∃ A : ZFSet.{0}, A.IsTransitive ∧ A.toSet.Countable ∧
      NoAronszajn.ZFC (fun x y : A ↦ x.val ∈ y.val) ∧
      NoAronszajn.NoAronszajnTreesAboveOmega1 (fun x y : A ↦ x.val ∈ y.val) := by
  obtain ⟨M, E, ct, wf, z, h⟩ := wellFoundedModel_of_vopenka v
  exact z.collapse h wf

/-- The original assertion about a set and a binary relation. -/
theorem noAronszajnTrees_of_vopenka {T : Cardinal.{u}} (v : NoAronszajn.IsVopenka T) :
    ∃ (M : Type) (E : M → M → Prop),
      NoAronszajn.ZFC E ∧ NoAronszajn.NoAronszajnTreesAboveOmega1 E := by
  obtain ⟨M, E, _, _, z, h⟩ := wellFoundedModel_of_vopenka v
  exact ⟨M, E, z, h⟩

end TreeProperty
