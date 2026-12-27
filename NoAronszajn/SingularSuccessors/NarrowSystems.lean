module

public import NoAronszajn.Forcing.BranchLemmas

/-!
# What we want of a forcing at the successor of a singular cardinal

Let μ be a singular strong limit cardinal. We want to know that, in V^F for a certain partial
ordering F, every tree of height μ⁺ with levels of size at most μ has a cofinal branch. This
statement by itself is not robust enough to be carried through a long proof. We shall be able to
prove it only for a forcing F which is larger than the one we are interested in, and then we have to
come back. And we shall apply it to trees which do not live in V^F, but in further extensions. So
what exactly should we prove about F? In this chapter we isolate the right statements, and we show
that they go down from V^F to V^P if the quotient F/P is sufficiently small. About μ itself nothing
is proved yet.

**The idea.** The argument of Magidor and Shelah has two steps. Let us write μ as an increasing
union of cof μ many sets of size less than μ, and let us say that two levels of the tree are
connected by the rank n if there are nodes x below y on them whose labels belong to the n-th set.
Any two levels are connected by some rank. The first step finds a single rank which connects any two
of cofinally many levels. What remains is a *narrow system*, with fewer than μ nodes on each level,
and the second step finds a cofinal branch through it. We turn this into a property of the forcing
F, and in doing so we forget how the levels came to be connected.

So we consider a tree with labels in a set V, and for every rank n < cof μ a set W_n of fewer than μ
labels. Moreover, for every rank n and every *key* k there is a relation between levels; we say that
two levels are connected by k and n. All that we require is this: if two levels are both connected
with a third one, by the same key and the same rank n, then there are related nodes on them with
labels in W_n. The size of the sets W_n is less than μ for each single rank, but it need not be
bounded below μ, and this is the point. The property `SomeRankHasBranch` says that the tree has a
cofinal branch whenever any two levels are connected by some key and some rank. We need the keys
because the tree may live in an extension C of V^F which is centered over V^F by few filters. Then
the statement that two levels are connected is replaced by several statements in V^F, one for each
filter. This will be explained in SingularSuccessors/TreesInInverseLimits.

Along with cofinal branches we need the second principle of Forcing/BranchLemmas: in V^F there
should be coherent choices for any fewer than μ tree-like relations on μ⁺. This is
`Iterations.CoherentChoicesAt` for the cardinals μ and μ⁺.

Now for the way back. Let π project F to P, and suppose that the quotient F/P is a union of at most
μ linked sets, that is, of sets any two of whose elements are compatible. The reader will know that
a forcing whose square has the μ⁺-chain condition adds no new cofinal branches to trees of height
μ⁺. The same is true here: if two conditions of the quotient put contradictory nodes on a branch,
then this happens already below some fixed level, and by the lemma on the anchor in
Forcing/BranchLemmas the branch can be found in V^P. For coherent choices the argument is the same.

The upshot is that it suffices to find the branches and the coherent choices in V^F. This is done in
SingularSuccessors/CofinalBranches, for partial orderings F which admit factorizations and generic
ultrafilters at sufficiently many cardinals below μ, and the results are used in
SingularSuccessors/GoodSingularCardinals.

## Main definitions

* `RankedTree`: a tree in which levels are connected by keys and ranks.
* `SomeRankHasBranch`: if any two levels are connected, then there is a cofinal branch.

## Main results

* `SomeRankHasBranch.descend`: this property goes down from V^F to V^P if disagreements are early,
  and so in particular if the quotient F/P is a union of at most μ linked sets.
-/

@[expose] public section

open Cardinal Set Order TauCeti.Forcing
universe u
noncomputable section

namespace TreeProperty
open Posets Iterations

/-! ### Trees with ranks

Now we define the property which was described in the introduction. In the ultrapower we shall look
at a single level above all levels of the tree, and we shall ask by which keys and ranks the levels
are connected with it. It is convenient if levels which are connected by the rank n are also
connected by every larger rank, with the same key.
-/

section
variable {μ : Cardinal.{u}} {P F K V : Type u} [Preorder P] [Preorder F]

/-- A P-name for a tree of height μ⁺ together with relations between levels, one for every key k ∈ K
and every rank n < cof μ. We read `read p k n i j` as "p forces that the levels i and j are
connected by k and n". -/
structure RankedTree (P : Type u) [Preorder P] (μ : Cardinal.{u}) (K V : Type u) where
  tree : TreeName P V (succ μ)
  /-- The set of labels which belongs to the rank n. -/
  labels : Idx μ.ord.cof → Set V
  few : ∀ n, #(labels n) < μ
  read : P → K → Idx μ.ord.cof → Idx (succ μ) → Idx (succ μ) → Prop
  mono : ∀ {p q k n i j}, q ≤ p → read p k n i j → read q k n i j
  up : ∀ {p k n m i j}, n ≤ m → read p k n i j → read p k m i j
  /-- If two levels are both connected with the level l, by the same key and rank, then there are
  related nodes on them whose labels belong to this rank. -/
  pair : ∀ {p k n i j l}, i < j → read p k n i l → read p k n j l →
    ∃ q ≤ p, ∃ u ∈ labels n, ∃ v ∈ labels n, tree.edge q (i, u) (j, v)

namespace RankedTree
variable (T : RankedTree P μ K V)

/-- The condition p forces that any two levels are connected by some key and some rank. -/
def Connects (p : P) : Prop := ∀ q ≤ p, ∀ i j, i < j → ∃ r ≤ q, ∃ k n, T.read r k n i j

/-- Relations in V^P, as relations in V^F. -/
def along (π : Projection F P) : RankedTree F μ K V where
  tree := T.tree.along π
  labels := T.labels
  few := T.few
  read f := T.read (π f)
  mono l := T.mono (π.mono l)
  up := T.up
  pair l h h' := by
    obtain ⟨q, hq, u, hu, v, hv, e⟩ := T.pair l h h'
    obtain ⟨f, hf, le⟩ := π.lift _ q hq
    exact ⟨f, hf, u, hu, v, hv, T.tree.mono le e⟩

end RankedTree

/-- Say that in V^P some rank has a cofinal branch if and only if the following is true for every
ranked tree with fewer than μ keys: if some condition forces that any two levels are connected, then
some condition forces a cofinal branch. (We need not ask that the second condition extends the first
one, for the first one can be made a part of the relations.) -/
def SomeRankHasBranch (P : Type u) [Preorder P] (μ : Cardinal.{u}) : Prop :=
  ∀ (K V : Type u) (T : RankedTree P μ K V), #K < μ → ∀ p, T.Connects p →
    ∃ q v, Nonempty (T.tree.Line q v)

/-- Let π project F to P with dense image, and suppose that disagreements are early. If some rank
has a cofinal branch in V^F, then this is also true in V^P. -/
theorem SomeRankHasBranch.descend {π : Projection F P} (S : SomeRankHasBranch F μ)
    (onto : π.HasDenseImage) (one : 1 < μ) (early : DisagreementsAreEarly π μ (succ μ)) :
    SomeRankHasBranch P μ := by
  intro K V T small p con
  obtain ⟨f, hf⟩ := onto p
  obtain ⟨g, v, ⟨L⟩⟩ := S K V (T.along π) small f fun g hg i j l ↦ by
    obtain ⟨q, hq, k, n, e⟩ := con (π g) ((π.mono hg).trans hf) i j l
    obtain ⟨r, hr, le⟩ := π.lift g q hq
    exact ⟨r, hr, k, n, T.mono le e⟩
  obtain ⟨q, _, L⟩ := TreeName.descend L early one
  exact ⟨q, v, L⟩

end

end TreeProperty
