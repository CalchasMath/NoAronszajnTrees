module

public import NoAronszajn.Forcing.BranchLemmas
public import NoAronszajn.Forcing.KnasterAndFactoring

/-!
# Factorizations, and generic ultrafilters

We now turn to successors of singular cardinals. Let μ be a singular strong limit cardinal, and
suppose that some forcing has added a tree of height μ⁺ with levels of size at most μ. Why should
this tree have a cofinal branch? The argument which we follow goes back to Magidor and Shelah. It
uses two tools, and it uses them at many cardinals a < μ: a factorization of the forcing into a
<a-closed part and a part with the a-chain condition, and an elementary embedding which lifts to the
generic extension. We have neither of them in this form. Our partial orderings are iterations and
not products, and the lifting of an embedding exists only in a further generic extension. So we have
to ask what the argument really needs. This chapter collects the answers.

**The idea.** First the factorization. Suppose that a partial ordering is the product of a <a-closed
one and one with the a-c.c. We need this only for two statements about names. If a many names for
elements of a set of size less than a are given, then some condition forces two of them to be equal.
And if fewer than a names for sets of ordinals below d are given, where d ≥ a is regular, then there
is, below some condition, an ordinal m such that each of these sets which has an element above m is
unbounded in d. Both statements go down along projections. So it suffices that the partial ordering
factors at a *up to projection*, in the sense of Forcing/NamesAndQuotients.

Secondly the embedding. The levels of the tree are the ordinals below μ⁺. We use fine ultrafilters
on the set of all sets z of at most μ levels; fine means that every level belongs to almost every z.
Suppose that such an ultrafilter extends to an ultrafilter in a further extension of V^C by a
partial ordering Q. In the usual proof one would now work in the ultrapower. We keep only the
forcing relation "the pair (c,q) forces that A holds for almost every z", where A is a property of z
which may be forced over C. Three laws are enough. If a pair forces a statement, so do its
extensions. If (c,q) forces A and B for almost every z, then some z and some extension of c satisfy
both. And if fewer than s properties cover all z which contain a given level, then some extension of
(c,q) decides that one of them holds for almost every z. A relation of this kind is called
`UltrafilterName` in the Lean text; the reader should think of a C × Q-name for an ultrafilter.

Branches are found in the following way. For every z we choose a level f z above all levels in z,
and we consider a node on the level f z. In the ultrapower this is a node above all levels of the
tree, and its predecessors form a cofinal branch. This branch lives in V^(C × Q) and not in V^C, and
this is where the difficulty begins. Now let us force with two copies of Q at once. If there is no
cofinal branch in V^C, then the branches given by the two copies are different, and they do not have
common nodes on arbitrarily high levels. This is `BranchNames.false_of_common_nodes`, the usual
lemma on mutually generic branches. It is the heart of the chapter; the rest is routine and may be
looked up when it is needed.

It remains to say where such ultrafilters come from. They come from embeddings j which lift to V^C,
where the lifting exists in V^(C × Q). For our iterations we find them in
GoodCardinals/UltrafiltersAtAPreparedCardinal.

What we have gained is a language in which the argument of Magidor and Shelah can be carried out for
iterations. The two main steps are contained in SingularSuccessors/ExcludingRanks and in
SingularSuccessors/CofinalBranches.

## Main definitions

* `BranchNames`: names for branches, one for each label.
* `UltrafilterName`: names for ultrafilters, reduced to their forcing relation.
* `TreeName.traceAt`: the branches which are given by such a name and by a choice of the levels f z.
* `Posets.UltrafilterData`: a partial ordering which adds an ultrafilter, with the closure and the
  chain condition which we need.
* `Posets.HasGenericUltrafilterAt`: all that the argument needs at a single cardinal.

## Main results

* `BranchNames.false_of_common_nodes`: if V^C has no cofinal branch, then the branches given by two
  copies of Q do not have common nodes on arbitrarily high levels.
* `Posets.collide_cover`: among a many names for elements of a small set two are forced to be equal.
* `Posets.exists_level`: for fewer than a names for sets of ordinals there is an ordinal m such that
  each of these sets is unbounded if it has an element above m.
-/

@[expose] public section

open Cardinal Set Order TauCeti.Forcing
open scoped Classical
universe u
noncomputable section

namespace TreeProperty
open Posets

/-! ### Mutually generic branches

We consider C-names for trees of height d with labels in V, as in Forcing/BranchLemmas. Recall that
we may restrict ourselves to cofinal branches along which the label is constant, if d remains
regular and if there are fewer than d labels.

Now let a further partial ordering Q be given, and C × Q-names for branches b_u, one for each label
u. We do not require that these branches are cofinal. The theorem of this section is the usual lemma
on mutually generic branches. Suppose that V^C has no cofinal branch. Then two of the branches which
are given by different copies of Q do not have common nodes on arbitrarily high levels. For
otherwise the possible nodes of the first branch would form a cofinal branch in V^C: if x and y are
two of them, then x lies below a node z of the second branch, and y lies below a node a of the
second branch which is above the level of z. But z and a belong to the same branch, so a is above
both x and y.
-/

section
variable {d : Cardinal.{u}} {C V Q : Type u} [Preorder C] [Preorder Q]

namespace TreeName
variable (N : TreeName C V d)

/-- No condition forces that the tree has a cofinal branch. -/
def HasNoBranch : Prop := ∀ c v, IsEmpty (N.Line c v)

/-- The part of the tree which consists of the nodes with labels in W. -/
def restrict (W : Set V) : TreeName C W d where
  edge c x y := N.edge c (x.1, x.2.val) (y.1, y.2.val)
  mono := N.mono
  trans := N.trans
  compare l := N.compare l

/-- If the tree has no cofinal branch, then neither has any part of it. -/
theorem HasNoBranch.restrict {N : TreeName C V d} (h : N.HasNoBranch) (W : Set V) :
    (N.restrict W).HasNoBranch :=
  fun c v ↦ ⟨fun L ↦ (h c v.val).false ⟨L.toCofinalSet, L.edge⟩⟩

end TreeName

/-- Names over C × Q for branches b_u through the tree N, one for each label u. Here `read c q u x`
says that (c,q) forces that x belongs to b_u. Two nodes of the same branch are related, below some
extension of c. The branches need not be cofinal. -/
structure BranchNames (N : TreeName C V d) (Q : Type u) [Preorder Q] where
  read : C → Q → V → TreeNode d V → Prop
  mono : ∀ {c r q s u x}, r ≤ c → s ≤ q → read c q u x → read r s u x
  compare : ∀ {c q u x y}, x.1 < y.1 → read c q u x → read c q u y → ∃ r ≤ c, N.edge r x y

namespace BranchNames
variable {N : TreeName C V d} (T : BranchNames N Q)

/-- Two copies of Q give different branches. Let C preserve the regularity of d, let there be fewer
than d labels, and suppose that no condition of C forces a cofinal branch through the tree. Then,
for labels u and v, it is impossible that the branch b_u of the first copy and the branch b_v of the
second one have common nodes on arbitrarily high levels, below given conditions c, q and s. -/
theorem false_of_common_nodes (reg : d.IsRegular) (safe : PosetPreservesRegular C d) (few : #V < d)
    (free : N.HasNoBranch) {u v : V} {c : C} {q s : Q} (high : ∀ r ≤ c, ∀ q' ≤ q, ∀ s' ≤ s, ∀ i,
      ∃ t ≤ r, ∃ a ≤ q', ∃ b ≤ s', ∃ x, i < x.1 ∧ T.read t a u x ∧ T.read t b v x) : False := by
  have _ : NoMaxOrder (Idx d) := noMaxOrder reg.aleph0_le
  -- We show that the possible nodes of the first branch form a cofinal branch in the extension by
  -- C. This contradicts our hypothesis.
  let live (r : C) (x : TreeNode d V) := ∃ q' ≤ q, T.read r q' u x
  -- Claim. Every possible node x of the first branch lies below a node z of the second branch, on
  -- an arbitrarily high level, where the condition in the second copy extends any given b. To see
  -- this we take the condition which forces x into the first branch, together with b. The common
  -- node z is then in the first branch together with x.
  have raise : ∀ r ≤ c, ∀ x, live r x → ∀ b ≤ s, ∀ i,
      ∃ t ≤ r, ∃ b' ≤ b, ∃ z, i < z.1 ∧ N.edge t x z ∧ T.read t b' v z := by
    rintro r hr x ⟨q', hq, hx⟩ b hb i
    obtain ⟨t, ht, q₁, h₁, b', h', z, hz, hi, hk⟩ := high r hr q' hq b hb (max x.1 i)
    obtain ⟨w, le, e⟩ := T.compare ((le_max_left _ _).trans_lt hz) (T.mono ht h₁ hx) hi
    exact ⟨w, le.trans ht, b', h', z, (le_max_right _ _).trans_lt hz, e, T.mono le le_rfl hk⟩
  obtain ⟨r, _, v, ⟨L⟩⟩ := N.exists_line safe few (c := c) live
    (fun h ⟨q', le, k⟩ ↦ ⟨q', le, T.mono h le_rfl k⟩) (fun r hr i ↦ by
      obtain ⟨t, ht, q', hq, _, _, x, hx, hi, _⟩ := high r hr q le_rfl s le_rfl i
      exact ⟨t, ht, x, hx, q', hq, hi⟩) (by
      -- Let x and y be possible nodes of the first branch. By the claim x lies below a node z of
      -- the second branch.
      intro r x y hr hx hy
      obtain ⟨t, ht, b, hb, z, _, xz, hz⟩ := raise r hr x hx s le_rfl x.1
      -- By the claim again, y lies below a node a of the second branch above the level of z, and we
      -- may extend the condition which has forced z. So z lies below a, and a is above both x and
      -- y.
      obtain ⟨p, hp, hy⟩ := hy
      obtain ⟨w, hw, b', hb', a, za, ya, ha⟩ :=
        raise t (ht.trans hr) y ⟨p, hp, T.mono ht le_rfl hy⟩ b hb z.1
      obtain ⟨e, he, edge⟩ := T.compare za (T.mono hw hb' hz) ha
      exact ⟨e, he.trans (hw.trans ht), a, N.trans (N.mono (he.trans hw) xz) edge, N.mono he ya⟩)
  exact (free r v).false L

end BranchNames

end

/-! ### Names for ultrafilters

We come to the second tool. The notion `UltrafilterName` depends on five parameters: the bound μ for
the size of the sets z, the number s of properties among which we can select, the partial ordering C
over which the properties are forced, the further forcing Q, and the set D whose subsets we
consider. If we choose a level f z for every z, we obtain names for branches through a given tree: x
belongs to b_u if, for almost every z, the node with label u on the level f z lies above x.
-/

section
variable {μ s : Cardinal.{u}} {C D Q V : Type u} [Preorder C] [Preorder Q]

/-- The subsets of D of size at most μ. Our ultrafilters live on this set. -/
abbrev SmallSet (μ : Cardinal.{u}) (D : Type u) := {s : Set D // #s ≤ μ}

/-- Say that a property of sets z, forced by conditions, is persistent if and only if it is
inherited by extensions of the condition. -/
def IsPersistent (F : SmallSet μ D → C → Prop) : Prop :=
  ∀ z, ∀ {c r}, r ≤ c → F z c → F z r

/-- A C × Q-name for a fine ultrafilter on the subsets of D of size at most μ, reduced to its
forcing relation. Read `yes c q A` as "(c,q) forces that A holds for almost every z". -/
structure UltrafilterName (μ s : Cardinal.{u}) (C Q D : Type u) [Preorder C] [Preorder Q] where
  yes : C → Q → (SmallSet μ D → C → Prop) → Prop
  mono : ∀ {r c w q A B}, r ≤ c → w ≤ q → (∀ z, ∀ v ≤ r, A z v → B z v) → yes c q A → yes r w B
  /-- Two properties which hold for almost every z hold together for some z, under some extension of
  c. -/
  meet : ∀ {c q A B}, yes c q A → yes c q B → ∃ z, ∃ r ≤ c, A z r ∧ B z r
  /-- If fewer than s persistent properties cover all z which contain the level x, then some
  extension of the pair forces that one of them holds for almost every z. -/
  select : ∀ (x : D) (I : Type u), #I < s → ∀ A : I → SmallSet μ D → C → Prop,
    (∀ i, IsPersistent (A i)) → ∀ c,
    (∀ z, x ∈ z.val → ∀ r ≤ c, ∃ v ≤ r, ∃ i, A i z v) →
    ∀ q, ∃ r ≤ c, ∃ t ≤ q, ∃ i, yes r t (A i)

/-- The branches which are given by a name F for an ultrafilter and a choice of levels f z. The node
x belongs to b_u if, for almost every z, the node with label u on the level f z lies above x. -/
def TreeName.traceAt {d : Cardinal.{u}} (N : TreeName C V d) (F : UltrafilterName μ s C Q (Idx d))
    (f : SmallSet μ (Idx d) → ElementName C (Idx d)) : BranchNames N Q where
  read c q u x := F.yes c q (fun z r ↦ ∃ y, (f z).read r y ∧ N.edge r x (y, u))
  mono h k v := F.mono h k (fun _ _ _ t ↦ t) v
  compare := by
    intro c q u x y lt hx hy
    obtain ⟨z, r, hr, ⟨t, ht, m⟩, ⟨w, hw, n⟩⟩ := F.meet hx hy
    obtain rfl := (f z).unique ht hw
    exact ⟨r, hr, N.compare lt m n⟩

end

/-! ### Two statements about names

Recall from Forcing/NamesAndQuotients that C factors at a if below each condition it is the
projection of a product of a <a-closed partial ordering and one with the a-c.c. In this case fewer
than a names have fewer than a possible values, below some condition (`Posets.compress_cover`). We
deduce the two statements about names which were mentioned in the introduction.
-/

namespace Posets
variable {a s t : Cardinal.{u}} {C I J P Q : Type u} [Preorder C] [Preorder P] [Preorder Q]

/-- Suppose that C factors at s beside a nonempty partial ordering P, and let at least s many
C-names be given for elements of a set of size less than s. Then some w ≤ c decides that two of the
names have the same value. -/
theorem collide_cover [Nonempty P] (H : FactorsUpToProjection s C P) (many : s ≤ #I) (few : #J < s)
    (c : C) (R : C → I → J → Prop) (mono : ∀ {w v i j}, w ≤ v → R v i j → R w i j)
    (dense : ∀ i, ∀ v ≤ c, ∃ w ≤ v, ∃ j, R w i j) :
    ∃ w ≤ c, ∃ i k, i ≠ k ∧ ∃ j, R w i j ∧ R w k j := by
  -- There are a condition w and a set A of fewer than s names with the following property: whenever
  -- some name is decided to be j below w, then some name in A is decided to be j as well, after a
  -- further extension.
  obtain ⟨w, hw, _, _, A, small, h⟩ := compress_cover (Q := PUnit.{u+1}) H
    (OnePointPoset.unit_closed s) few (fun v _ _ j i ↦ R v i j) (fun l _ _ k ↦ mono l k) c ⟨⟩
  -- There are at least s names, so we may choose one of them, i, outside of A, and we decide its
  -- value j. Then some i' in A is decided to be j as well, and i' is not i.
  obtain ⟨i, ni⟩ : ∃ i, i ∉ A := by
    by_contra! all
    exact small.not_ge (many.trans (mk_univ.ge.trans (mk_le_mk_of_subset fun i _ ↦ all i)))
  obtain ⟨v, hv, j, k⟩ := dense i w hw
  obtain ⟨i', hi', r, hr, _, _, k'⟩ := h v hv ⟨⟩ le_rfl (Classical.arbitrary P) j i k
  exact ⟨r, (hr.trans hv).trans hw, i, i', fun e ↦ ni (e ▸ hi'), j, mono hr k, k'⟩

/-- Suppose that C factors at t beside P, and let fewer than t names over C × P for sets of ordinals
below d be given, where d ≥ t is regular. Then below some r ≤ c there is an ordinal m such that each
of these sets is unbounded in d if it has an element which is at least m. -/
theorem exists_level {d : Cardinal.{u}} (H : FactorsUpToProjection t C P) (few : #I < t)
    (reg : d.IsRegular) (td : t ≤ d) (c : C) (R : C → P → I → Idx d → Prop)
    (mono : ∀ {w v p q i x}, w ≤ v → p ≤ q → R v q i x → R w p i x) :
    ∃ r ≤ c, ∃ m, ∀ v ≤ r, ∀ p i, ∀ x ≥ m, R v p i x → ∀ l, ∃ w ≤ v, ∃ q ≤ p, ∃ y, l < y ∧
      R w q i y := by
  -- By the factorization fewer than t bounds are sufficient for those sets which can be forced to
  -- be bounded. Let m be larger than all of them.
  obtain ⟨r, hr, _, _, A, small, h⟩ := compress_cover (Q := PUnit.{u+1}) H
    (OnePointPoset.unit_closed t) few (fun v _ p i b ↦ ∀ w ≤ v, ∀ q ≤ p, ∀ y, b < y → ¬R w q i y)
    (fun l _ k no w hw q hq ↦ no w (hw.trans l) q (hq.trans k)) c ⟨⟩
  obtain ⟨m, hm⟩ := exists_strict_bound reg (small.trans_le td) Subtype.val
  refine ⟨r, hr, m, fun v hv p i x mx e l ↦ ?_⟩
  by_contra! no
  obtain ⟨b, hb, w, hw, q, hq, no⟩ := h v hv ⟨⟩ le_rfl p i l no
  exact no w le_rfl q le_rfl x ((hm ⟨b, hb⟩).trans_le mx) (mono hw hq e)

/-- If C factors at a, then so does the product of C with a <a-closed partial ordering S. -/
theorem FactorsUpToProjection.add_closed {S : Type u} [Preorder S] (H : FactorsUpToProjection a C P)
    (cl : IsLtClosed.{u, u} a S) : FactorsUpToProjection a (C × S) P := by
  refine ⟨H.reg, fun c ↦ ?_⟩
  obtain ⟨Q, L, _, _, cq, cc, π, z, h⟩ := H.cover c.1
  let e : ((Q × S) × L) ≃o ((Q × L) × S) := {
    toFun x := ((x.1.1, x.2), x.1.2)
    invFun x := ((x.1.1, x.2), x.1.2)
    left_inv _ := rfl
    right_inv _ := rfl
    map_rel_iff' := ⟨fun h ↦ ⟨⟨h.1.1, h.2⟩, h.1.2⟩, fun h ↦ ⟨⟨h.1.1, h.2⟩, h.1.2⟩⟩ }
  exact ⟨Q × S, L, _, _, closed_prod cq cl, cc,
    (projectionOfIso e).comp (π.prod (Projection.refl S)),
    ((z.1, c.2), z.2), h, le_rfl⟩

end Posets

/-- The partial ordering C factors at x, up to projection, beside every a-Knaster partial ordering.
-/
def FactorsBesideKnaster (a x : Cardinal.{u}) (C : Type u) [Preorder C] : Prop :=
  ∀ (Y : Type u) [Preorder Y], IsKnasterAt a Y → FactorsUpToProjection x C Y

/-! ### What we need at one cardinal

Let a be a regular cardinal below μ, and let C be a partial ordering. (It is neither closed nor
distributive.) There is a further forcing Q × X which adds a generic ultrafilter; Q is closed, and X
is a-Knaster. We compare a many independent copies of Q. Factoring C at a preserves enough
distinct copies for a collision. Factoring it at t > a bounds the exceptional levels for
all pairs of copies simultaneously.

The conditions of Q are compared in two ways: by the ordering of Q, which belongs to V, and by what
the conditions of C force, which is less demanding. The reader should think of the term forcing for
a C-name for a partial ordering.
-/

namespace Posets
open Iterations
variable {μ k a t : Cardinal.{u}} {C D Q : Type u} [Preorder C] [Preorder Q]

/-- A partial ordering Q in the ground model together with a C-name R for a coarser partial ordering
of the same set. We ask that R can be corrected (`patch`), and that it is closed for names of short
descending sequences (`closed`). -/
structure ForcedOrdering (k : Cardinal.{u}) (C Q : Type u) [Preorder C] [Preorder Q] where
  /-- The C-name for the coarser partial ordering of Q. -/
  R : PosetName C Q
  ext : ∀ {c q r}, q ≤ r → R.le c q r
  /-- If c forces that q extends r, then some extension s of r in the sense of Q is forced by c to
  be an extension of q. -/
  patch : ∀ {c q r}, R.le c q r → ∃ s ≤ r, R.le c s q
  /-- Let fewer than k names for elements of Q be given, along a well-ordering, and suppose that c
  forces them to form a descending sequence. Then some r ≤ c forces a single element of Q to be
  below all of them. -/
  closed : ∀ (I : Type u) [LinearOrder I] [WellFoundedLT I], #I < k →
    ∀ (f : I → ElementName C Q) (c : C),
    (∀ i j, i ≤ j → ∀ r ≤ c, ∀ x y, (f i).read r x → (f j).read r y → R.le r y x) →
    ∃ r ≤ c, ∃ q, ∀ t ≤ r, ∀ i y, (f i).read t y → R.le t q y

/-- The data at the cardinal a for the argument of Magidor and Shelah. The partial ordering Q × X
adds a fine ultrafilter on the sets of at most μ levels, where the levels are the elements of D.
Here a < t ≤ μ. We use a copies of Q. The partial ordering Q is <t-closed and X is
a-Knaster. -/
structure UltrafilterData (μ a t : Cardinal.{u}) (C D : Type u) [Preorder C] where
  Q : Type u
  X : Type u
  [qo : Preorder Q]
  [xo : Preorder X]
  [nq : Nonempty Q]
  [nx : Nonempty X]
  gap : a < t
  upper : t ≤ μ
  cl : IsLtClosed.{u, u} t Q
  thin : IsKnasterAt a X
  /-- The name for the ultrafilter. It selects among fewer properties than there are copies of Q. -/
  test : UltrafilterName μ a C (Q × X) D
  /-- A second ordering of Q, in V^C, in which names for descending sequences of length at most cof
  μ have lower bounds. -/
  names : ForcedOrdering (succ μ.ord.cof) C Q
  /-- What is forced for almost every z is also forced by the extensions in the sense of V^C. -/
  soft : ∀ {c q r x} {A : SmallSet μ D → C → Prop}, names.R.le c r q → test.yes c (q, x) A →
    test.yes c (r, x) A

attribute [instance] UltrafilterData.qo UltrafilterData.xo UltrafilterData.nq UltrafilterData.nx

/-- Say that C has a generic ultrafilter at a if and only if there are data as above, where the
levels are the ordinals below μ⁺, such that C factors at a and t beside every a-Knaster
partial ordering. -/
def HasGenericUltrafilterAt (μ a : Cardinal.{u}) (C : Type u) [Preorder C] : Prop :=
  ∃ t, Nonempty (UltrafilterData μ a t C (Idx (succ μ))) ∧
    FactorsBesideKnaster a a C ∧ FactorsBesideKnaster a t C

/-- In a function which assigns a condition of Q to every i < a we can extend the values at two
places independently of each other. -/
theorem exists_two_values {i j : Idx a} (ne : i ≠ j) (f : Idx a → Q) {x y : Q} (hx : x ≤ f i)
    (hy : y ≤ f j) : ∃ g ≤ f, g i = x ∧ g j = y :=
  ⟨Function.update (Function.update f i x) j y,
    update_le_iff.mpr ⟨hy, fun _ _ ↦ update_le_self_iff.mpr hx _⟩,
    by rw [Function.update_of_ne ne, Function.update_self], Function.update_self _ _ _⟩

end Posets

end TreeProperty
