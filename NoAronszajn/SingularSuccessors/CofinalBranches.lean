module

public import NoAronszajn.SingularSuccessors.ExcludingRanks
public import NoAronszajn.SingularSuccessors.GenericUltrafilters
public import NoAronszajn.SingularSuccessors.NarrowSystems

/-!
# Cofinal branches at the successor of a singular cardinal

Let μ be a singular strong limit cardinal, and let F be a partial ordering. In
SingularSuccessors/NarrowSystems we said what we want to know about V^F. If any two levels of a
ranked tree are connected by some key and some rank, then there should be a cofinal branch.
Moreover, any fewer than μ tree-like relations on μ⁺ should have coherent choices. In this chapter
we prove this for partial orderings which admit factorizations and generic ultrafilters at
sufficiently many cardinals below μ.

**The idea.** Suppose first that we are given a tree of height μ⁺ with few nodes on each level, any
two levels of which contain related nodes. This is the second step in the argument of Magidor and
Shelah. Suppose that a further forcing Q adds a fine ultrafilter on the set of all small sets z of
levels. We choose a level f(z) above z for each z. Now every label u gives us a branch b_u in the
extension by Q: a node belongs to it if, for almost every z, it lies below the node with the label u
on the level f(z). These branches need not be cofinal, but every level contains a node of one of
them. Towards a contradiction, suppose that V^F has no cofinal branch. We take mutually generic
copies of Q, more than there are labels. As there are not too many copies, there is a single level d
with the following property: if two branches which are given by different copies have a common node
above d, then they have common nodes on arbitrarily high levels. Now every copy has a node above d
on one of its branches, and there are more copies than possibilities for this node. So two copies
share a node above d. Hence they have common nodes on arbitrarily high levels, and this contradicts
the lemma on mutually generic branches.

Now let a ranked tree be given. The key observation is that the argument above still tells us
something if we apply it to the nodes whose labels belong to a single rank n < cof μ: if there is no
cofinal branch, then it can be *avoided* that two levels contain related nodes of this kind. This
means the following. For every level x let a set A_x of fewer than a levels above x be given. Then
there is a small set T of levels such that, for every level y, one of the sets A_x with x ∈ T
contains no level which is connected with y. For suppose that this is not so. Then for every small
set z of levels there is a level f(z) which contains nodes above nodes of some level in each A_x
with x ∈ z. We use these f(z) in the definition of the branches. For every level d, each copy now
has a node on one of the levels in A_d. These are few, and we obtain the same contradiction as
before.

How does this help? In V^(F × Q) we have a level above all levels of the tree, namely the level
which is given by f in the ultrapower. For every level x of the tree this level is connected with x
by some key and some rank. Suppose that F factors at a regular cardinal a and that Q is <a-closed,
and fix a rank n. By the usual argument for such products every q ∈ Q has, for every x, an extension
q_x and a set A_x of fewer than a levels above x with the following property. Whenever a further
extension gives a level y above x the rank n, together with some key, then it can be extended so
that one of the levels in A_x has the same key and the rank n too; and then this level is connected
with y. So q_x excludes the rank n at all levels y which are not connected with any level in A_x.
Since this connection can be avoided, one of μ many extensions of q excludes the rank n at y, for
every sufficiently high level y. This is what we need in order to apply the recursion of
SingularSuccessors/ExcludingRanks. It gives us a condition which excludes cofinally many ranks at a
single level y, and this is absurd, since y has some rank, and then all larger ranks as well.

One point deserves attention. The number of labels which belong to the rank n need not be bounded
below μ when n grows, and so the first argument needs generic ultrafilters at arbitrarily large
cardinals below μ. On the other hand, the ranks in the ultrapower are defined with the help of a
single one. There is no conflict, because the statement that connections can be avoided does not
mention any ultrafilter.

The argument for coherent choices is similar. Instead of nodes we have ordinals below μ⁺, and for
every relation <_x the generic ultrafilter gives a branch b_x. As before there is an ordinal m such
that the branches b_x of two copies have arbitrarily large common elements as soon as both of them
contain m. Then they fit together: if i belongs to the first one and j > i to the second one, then
both lie below a common element, and so i <_x j. Now we let the set L_i consist of those x for which
two different copies of Q allow that m and i belong to b_x. If i < j and x belongs to L_i and to
L_j, then we may use different copies for i and for j, and we conclude that i <_x j. And the set L_i
is large, because there are more copies than relations.

The upshot is that from now on we need not think about ultrafilters. We say that F is *suitable at
μ* if it satisfies the hypotheses of these arguments; this is `Posets.IsSuitableAt` in the Lean
text. A partial ordering which is suitable at μ has the two properties which we want. That the
partial orderings of our proof are suitable is shown in GoodCardinals/SupremaOfHeights.

## Main definitions

* `CanAvoid`: it can be avoided that two levels are connected.
* `Posets.IsSuitableAt`: the partial ordering F is suitable at μ.

## Main results

* `false_of_many_copies`: the contradiction which comes from many copies of Q.
* `canAvoid`: if a tree has no cofinal branch, then it can be avoided that two levels contain
  related nodes.
* `exists_pruning`: extensions which exclude a given rank.
* `Posets.IsSuitableAt.someRankHasBranch`: a ranked tree in which any two levels are connected has a
  cofinal branch.
* `Posets.IsSuitableAt.coherentChoices`: there are coherent choices at μ⁺.
-/

@[expose] public section

open Cardinal Set Order TauCeti.Forcing
universe u
noncomputable section

namespace TreeProperty
open Posets
variable {μ a a' t : Cardinal.{u}} {C V : Type u} [Preorder C]

/-! ### Many copies, and few nodes

We are given names for branches b_u, and we consider a many independent copies of the partial
ordering which adds them. The number of all pairs of branches is less than the second cardinal at
which C factors. So there is a level d such that any two of these branches have common nodes on
arbitrarily high levels if they have one above d. Then we count the possibilities for a node above
d, and the factorization at the number of copies gives us two copies with the same node. This
contradicts the lemma on mutually generic branches.
-/

section
variable {N : TreeName C V (succ μ)} (R : UltrafilterData μ a t C (Idx (succ μ)))
    (G : BranchNames N (R.Q × R.X))

/-- The contradiction. Let C preserve the regularity of μ⁺, and suppose that C factors at a and at t
as above. Suppose that there are fewer labels than copies of Q, that no condition forces a cofinal
branch, and that for every level d we have a name A d for a set of fewer than a levels above d. Then
it is impossible that below c, for every d, every condition of Q has extensions which force that one
of the branches has a node on a level in A d. -/
theorem false_of_many_copies (inf : ℵ₀ ≤ a) (safe : PosetPreservesRegular C (succ μ))
    (h₁ : FactorsBesideKnaster a a C) (h₂ : FactorsBesideKnaster a t C) (few : #V < a)
    (free : N.HasNoBranch) (c : C)
    (A : Idx (succ μ) → ElementName C {S : Set (Idx (succ μ)) // #S < a})
    (tail : ∀ d r S, (A d).read r S → ∀ z ∈ S.val, d < z)
    (hit : ∀ d r S, r ≤ c → (A d).read r S → ∀ q, ∃ w ≤ r, ∃ s ≤ q, ∃ x u, ∃ z : S.val, ∃ v,
      G.read w (s, x) u (z.val, v)) : False := by
  have reg := isRegular_succ ((inf.trans R.gap.le).trans R.upper)
  have sa : #(Idx a) = a := mk_ord_toType a
  -- Let r consist of two copies and two labels. We consider the levels on which the corresponding
  -- branches have a common node. There are fewer than t possibilities for r. So the factorization
  -- at t gives a condition w and a level d such that two of these branches have common nodes on
  -- arbitrarily high levels if they have one above d.
  obtain ⟨w, hw, d, high⟩ := exists_level ((h₂ _ (R.thin.prod R.thin inf)).add_closed
    (closed_pi fun _ ↦ R.cl)) ((prod_bound inf (prod_bound inf sa.le sa.le)
      (prod_bound inf few.le few.le)).trans_lt R.gap) reg (R.upper.trans (le_succ μ))
    (c, Classical.arbitrary _) (fun b (p : R.X × R.X) (r : (Idx a × Idx a) × V × V) l ↦ ∃ v,
      G.read b.1 (b.2 r.1.1, p.1) r.2.1 (l, v) ∧ G.read b.1 (b.2 r.1.2, p.2) r.2.2 (l, v))
    fun l l' ↦ Exists.imp fun _ e ↦
      ⟨G.mono l.1 ⟨l.2 _, l'.1⟩ e.1, G.mono l.1 ⟨l.2 _, l'.2⟩ e.2⟩
  -- We decide the set S = A d. By hypothesis every copy has, densely often, a node on one of the
  -- levels in S. There are more copies than such nodes, and so by the factorization at a two copies
  -- have the same node. It lies above d.
  obtain ⟨w₁, l₁, S, hS⟩ := (A d).dense w.1
  obtain ⟨b, hb, i, j, ne, l, ⟨x, u, k⟩, ⟨x', u', k'⟩⟩ := collide_cover ((h₁ _ R.thin).add_closed
    (closed_pi fun _ ↦ R.cl.mono R.gap.le)) sa.ge
    (prod_small inf S.property few) (w₁, w.2)
    (fun b i (l : S.val × V) ↦ ∃ x u, G.read b.1 (b.2 i, x) u (l.1.val, l.2))
    (fun {w v i _} l ⟨x, u, k⟩ ↦
      ⟨x, u, G.mono l.1 (show (w.2 i, x) ≤ (v.2 i, x) from ⟨l.2 i, le_rfl⟩) k⟩) fun i b hb ↦ by
      obtain ⟨r, hr, s, hs, x, u, z, v, k⟩ :=
        hit d b.1 S (hb.1.trans (l₁.trans hw.1)) ((A d).mono hb.1 hS) (b.2 i)
      refine ⟨(r, Function.update b.2 i s), ⟨hr, update_le_self_iff.mpr hs⟩, (z, v), x, u, ?_⟩
      rwa [show (r, Function.update b.2 i s).2 i = s from Function.update_self _ _ _]
  -- So these two copies have common nodes on arbitrarily high levels. This contradicts the lemma on
  -- mutually generic branches.
  refine G.false_of_common_nodes reg safe ((few.trans R.gap).trans_le (R.upper.trans
    (le_succ μ))) free (u := u) (v := u') (c := b.1) (q := (b.2 i, x)) (s := (b.2 j, x'))
      fun r hr q hq s hs m ↦ ?_
  obtain ⟨f, hf, e, e'⟩ := exists_two_values ne b.2 hq.1 hs.1
  obtain ⟨t, ht, p, hp, y, my, v, a, a'⟩ := high (r, f)
    (le_trans (show (r, f) ≤ b from ⟨hr, hf⟩) (hb.trans ⟨l₁, le_rfl⟩)) (q.2, s.2) ((i, j), u, u')
    l.1.val (tail _ _ _ hS _ l.1.property).le
    ⟨l.2, G.mono hr ⟨hf i, hq.2⟩ k, G.mono hr ⟨hf j, hs.2⟩ k'⟩ m
  exact ⟨t.1, ht.1, (t.2 i, p.1), ⟨(ht.2 i).trans e.le, hp.1⟩, (t.2 j, p.2),
    ⟨(ht.2 j).trans e'.le, hp.2⟩, (y, v), my, a, a'⟩

end

/-! ### Connections can be avoided

We are given a tree without cofinal branches. We show that it can be avoided that two levels contain
related nodes. The proof is by contradiction. If this cannot be avoided below c, then we find for
every small set z of levels a name f(z) for a level which contains nodes above nodes of a level in
A_x, for every x ∈ z. These f(z) are used in the definition of the branches.
-/

/-- Say that a relation between levels can be avoided if and only if the following holds, where
`Low c z y` is read as "c forces that z and y are connected". Let A x be a name for a set of fewer
than a levels above x, for every level x. Then below every condition there are a condition r and a
set T of at most μ levels such that, for every level y, it is forced by densely many conditions
below r that for some x ∈ T no level in A x is connected with y. -/
def CanAvoid (μ a : Cardinal.{u}) (Low : C → Idx (succ μ) → Idx (succ μ) → Prop) : Prop :=
  ∀ A : Idx (succ μ) → ElementName C {S : Set (Idx (succ μ)) // #S < a},
    (∀ x r S, (A x).read r S → ∀ z ∈ S.val, x < z) →
    ∀ c, ∃ r ≤ c, ∃ T : SmallSet μ (Idx (succ μ)), ∀ y, ∀ v ≤ r, ∃ w ≤ v, ∃ x ∈ T.val, ∃ S,
      (A x).read w S ∧ ∀ s ≤ w, ∀ z ∈ S.val, ¬Low s z y

/-- If the tree N has no cofinal branches, then it can be avoided that two levels contain related
nodes. We assume that C has a generic ultrafilter at some a' ≥ a which is larger than the number of
labels, and that C preserves the regularity of μ⁺. -/
theorem canAvoid {N : TreeName C V (succ μ)} (free : N.HasNoBranch)
    (h : HasGenericUltrafilterAt μ a' C) (l : a ≤ a') (few : #V < a')
    (safe : PosetPreservesRegular C (succ μ)) :
    CanAvoid μ a fun c x y ↦ ∃ u v, N.edge c (x, u) (y, v) := by
  obtain ⟨t, ⟨R⟩, h₁, h₂⟩ := h
  have inf := (h₁ _ R.thin).reg.aleph0_le
  intro A tail c
  -- Towards a contradiction, suppose that below c related nodes cannot be avoided. Then for every
  -- small set z of levels there is a name f z for a level y with the following property: for every
  -- x in z, densely often, some level in A x contains a node below a node on the level y.
  by_contra! bad
  choose f hf using fun z : SmallSet μ (Idx (succ μ)) ↦ ElementName.choose_below c
    (fun r y ↦ ∀ w ≤ r, ∀ x ∈ z.val, ∀ S, (A x).read w S →
      ∃ s ≤ w, ∃ b ∈ S.val, ∃ u v, N.edge s (b, u) (y, v)) (fun r hr ↦ by
        obtain ⟨y, v, hv, k⟩ := bad r hr z
        exact ⟨v, hv, y, k⟩) fun l k w hw ↦ k w (hw.trans l)
  -- We consider the branches which are given by the generic ultrafilter and by the levels f z. It
  -- remains to verify the last hypothesis of the preceding theorem.
  refine false_of_many_copies R (N.traceAt R.test f) inf safe h₁ h₂ few free c
    (fun x ↦ (A x).map fun S ↦ ⟨S.val, S.property.trans_le l⟩) (fun d r _ ⟨S, hS, e⟩ ↦ by
      subst e
      exact tail d r S hS) ?_
  rintro d r _ hr ⟨S, hS, rfl⟩ q
  -- For almost every z the level d belongs to z, and so f z contains a node above a node on some
  -- level in A d. There are fewer possibilities for this level and for the two labels than there
  -- are properties among which the ultrafilter can select. So it selects one of them.
  let P (l : V × S.val × V) (z : SmallSet μ (Idx (succ μ))) (v : C) :=
    ∃ y, (f z).read v y ∧ N.edge v (l.2.1.val, l.2.2) (y, l.1)
  obtain ⟨s, hs, t, ht, l, yes⟩ := R.test.select d _
    (prod_small inf few (prod_small inf (S.property.trans_le l) few)) P
    (fun l z _ _ le ⟨y, hy, e⟩ ↦ ⟨y, (f z).mono le hy, N.mono le e⟩) r (fun z hz v hv ↦ by
      obtain ⟨s, hs, y, hy⟩ := (f z).dense v
      have sr := hs.trans hv
      obtain ⟨w, hw, b, hb, u, u', e⟩ :=
        hf z s (sr.trans hr) y hy s le_rfl d hz S ((A d).mono sr hS)
      exact ⟨w, hw.trans hs, (u', ⟨b, hb⟩, u), y, (f z).mono hw hy, e⟩) (q, Classical.arbitrary R.X)
  exact ⟨s, hs, t.1, ht.1, t.2, l.1, l.2.1, l.2.2, yes⟩

/-! ### Excluding a single rank

Let P be the part of the further forcing which need not be closed. We consider a relation
`read c q p k x` which is inherited by extensions; later on it will say that (c,q,p) gives the level
x the key k, together with a fixed rank. Two levels with the same key are connected, and we suppose
that this connection can be avoided. Then every q has μ many extensions, given by C-names, such that
for every high level y one of them excludes that y has a key.
-/

section
variable {P Q K : Type u} [Preorder P] [Preorder Q]

/-- All elements of a set with at most a elements occur in some sequence of length a. The places
which are not needed are filled with a given element d. -/
theorem padded {X : Type u} (A : Set X) (size : #A ≤ a) (d : X) :
    ∃ f : Idx a → X, ∀ x ∈ A, ∃ i, f i = x := by
  obtain ⟨g⟩ := (Cardinal.le_def A (Idx a)).mp (size.trans (mk_ord_toType _).ge)
  exact ⟨Function.extend g Subtype.val fun _ ↦ d, fun x hx ↦
    ⟨g ⟨x, hx⟩, g.injective.extend_apply _ _ ⟨x, hx⟩⟩⟩

/-- Extensions which exclude a rank. Suppose that C preserves the regularity of μ⁺ and factors at a
beside P, where a ≤ μ, that Q is <a-closed, and that there are fewer than a keys. If two levels x <
y have the same key, as given by the same conditions (c,q,p), then some extension of c forces x and
y to be connected (`pair`), and we suppose that this can be avoided. Then for all c and q there are
an extension r of c, a level l and μ many names for extensions of q such that, for every y above l,
it is dense below r that one of these names excludes that y has a key. -/
theorem exists_pruning (am : a ≤ μ) (H : FactorsUpToProjection a C P) (cq : IsLtClosed.{u, u} a Q)
    (safe : PosetPreservesRegular C (succ μ)) (small : #K < a)
    (read : C → Q → P → K → Idx (succ μ) → Prop)
    (mono : ∀ {c r q s p v k x}, r ≤ c → s ≤ q → v ≤ p → read c q p k x → read r s v k x)
    {Low : C → Idx (succ μ) → Idx (succ μ) → Prop}
    (pair : ∀ c q p k x y, x < y → read c q p k x → read c q p k y → ∃ r ≤ c, Low r x y)
    (avoid : CanAvoid μ a Low) (c : C) (q : Q) :
    ∃ r ≤ c, ∃ (l : Idx (succ μ)) (next : Idx μ → ElementName C Q),
      (∀ k s x, (next k).read s x → x ≤ q) ∧
      ∀ y, l < y → ∀ v ≤ r, ∃ w ≤ v, ∃ i, ∀ s ≤ w, ∀ x, (next i).read s x →
        ∀ s' ≤ s, ∀ x' ≤ x, ∀ p k, ¬read s' x' p k y := by
  have reg := isRegular_succ (H.reg.aleph0_le.trans am)
  -- For every level x we have a name h x for a pair which consists of an extension of q and of a
  -- set of fewer than a levels above x. If an extension of this pair gives a level y above x some
  -- key, then a further extension gives the same key to a level of the set.
  have pairs (x : Idx (succ μ)) : ∃ h : ElementName C (Q × {S : Set (Idx (succ μ)) // #S < a}),
      ∀ c v, h.read c v → v.1 ≤ q ∧ (∀ z ∈ v.2.val, x < z) ∧ ∀ r ≤ c, ∀ s ≤ v.1, ∀ p k y, x < y →
        read r s p k y → ∃ z ∈ v.2.val, ∃ r' ≤ r, ∃ p' ≤ p, read r' s p' k z := by
    refine ElementName.choose_mono _ (fun c ↦ ?_)
      fun l h ↦ ⟨h.1, h.2.1, fun r hr ↦ h.2.2 r (hr.trans l)⟩
    obtain ⟨c', hc, q', hq, A, few, h⟩ := compress_cover H cq small
      (fun c q p k y ↦ x < y ∧ read c q p k y) (fun l l' l'' h ↦ ⟨h.1, mono l l' l'' h.2⟩) c q
    refine ⟨c', hc, (q', ⟨A ∩ Ioi x, (mk_le_mk_of_subset inter_subset_left).trans_lt few⟩), hq,
      fun z hz ↦ hz.2, fun r hr s hs p k y xy e ↦ ?_⟩
    obtain ⟨z, hz, r', hr', p', hp', xz, e'⟩ := h r hr s hs p k y ⟨xy, e⟩
    exact ⟨z, ⟨hz, xz⟩, r', hr', p', hp', mono le_rfl hs le_rfl e'⟩
  choose h spec using pairs
  -- By assumption there is a set T of at most μ levels such that, for every y, one of the sets
  -- which belong to these levels contains no level which is connected with y. The names which we
  -- need are the extensions of q which belong to the elements of T.
  obtain ⟨r, hr, T, ban⟩ := avoid (fun x ↦ (h x).map Prod.snd) (fun x c _ ⟨v, hv, e⟩ ↦ by
    subst e
    exact (spec x c v hv).2.1) c
  -- There are at most μ many sets of levels which belong to elements of T. So below some extension
  -- we find a level l above all their elements, and above the elements of T.
  choose top above using fun S : {S : Set (Idx (succ μ)) // #S < a} ↦
    exists_strict_bound reg (S.property.trans_le (am.trans (le_succ μ))) Subtype.val
  obtain ⟨n, hn⟩ := exists_name_above safe (I := T.val) (T.property.trans_lt (lt_succ μ))
    fun x ↦ (h x).map fun v ↦ max x.val (top v.2)
  obtain ⟨r', hr', l, hl⟩ := n.dense r
  obtain ⟨e, he⟩ := padded T.val T.property l
  refine ⟨r', hr'.trans hr, l, fun i ↦ (h (e i)).map Prod.fst, ?_, fun y ly v hv ↦ ?_⟩
  · rintro i s _ ⟨v, hv, rfl⟩
    exact (spec _ s v hv).1
  obtain ⟨w, hw, _, hx, _, ⟨b, hb, rfl⟩, no⟩ := ban y v (hv.trans hr')
  obtain ⟨i, rfl⟩ := he _ hx
  refine ⟨w, hw, i, ?_⟩
  -- Towards a contradiction, suppose that an extension of the i-th name gives y a key. Then some
  -- level z in the i-th set has the same key, after a further extension. So z and y are connected.
  rintro s hs _ ⟨b', hb', rfl⟩ s' hs' x' hx' p k yes
  obtain rfl := (h _).unique hb' ((h _).mono hs hb)
  obtain ⟨low, high⟩ := max_lt_iff.mp ((hn ⟨e i, hx⟩ s _ l ⟨b', hb', rfl⟩
    (n.mono (hs.trans (hw.trans hv)) hl)).trans ly)
  obtain ⟨z, hz, r₁, l₁, p', hp', yes'⟩ := (spec _ s b' hb').2.2 s' hs' x' hx' p k y low yes
  obtain ⟨r₂, l₂, con⟩ :=
    pair r₁ x' p' k z y ((above _ ⟨z, hz⟩).trans high) yes' (mono l₁ le_rfl hp' yes)
  exact no r₂ (l₂.trans (l₁.trans (hs'.trans hs))) z hz con

end

/-! ### Coherent choices

For every x in a set J let a name for a tree-like relation <_x on μ⁺ be given. The generic
ultrafilter gives us a name for a branch b_x: it contains i if i <_x f(z) for almost every z.
Consider the branches b_x which are given by two mutually generic copies of Q. If they have
arbitrarily large common elements, then they fit together: for i in the first one and j > i in the
second one we have i <_x j, since both lie below a common element. As there are few copies and few
relations, there is an ordinal m such that this is the case as soon as both branches contain m. So
we define L_i as the set of those x for which two different copies allow that b_x contains both m
and i. If x belongs to L_i and to L_j, then we choose different copies for i and for j, and obtain i
<_x j.

It remains to see that L_i is large, for i above m. We claim that some j > i has the property that
L_i contains, densely often, every x such that m <_x j and i <_x j. For otherwise we may consider j
= f(z) for every z. Each copy of Q selects an x which does not belong to L_i, but such that m and i
belong to b_x. Since there are more copies than elements of J, two copies select the same x. But
this means that x belongs to L_i.
-/

/-- Let C have a generic ultrafilter at a. Then any fewer than a tree-like relations on μ⁺ have
coherent choices, below some extension of a given condition c. -/
theorem Posets.TreelikeRelations.exists_coherent {J : Type u} (T : TreelikeRelations C J (succ μ))
    (h : HasGenericUltrafilterAt μ a C) (few : #J < a) (c : C) :
    ∃ r ≤ c, Nonempty (T.CoherentChoices r) := by
  obtain ⟨t, ⟨R⟩, h₁, h₂⟩ := h
  have inf := (h₁ _ R.thin).reg.aleph0_le
  have sa : #(Idx a) = a := mk_ord_toType a
  have reg := isRegular_succ ((inf.trans R.gap.le).trans R.upper)
  -- For every small set z of ordinals let f z be larger than all of them. We read `On p q x i` as
  -- "the ordinal i belongs to the branch b_x": for almost every z we have i < f z and i <_x f z. If
  -- i < j both belong to b_x, then i <_x j.
  choose f hf using fun z : SmallSet μ (Idx (succ μ)) ↦
    exists_strict_bound reg (z.property.trans_lt (lt_succ μ)) Subtype.val
  let On (p : C) (q : R.Q × R.X) (x : J) (i : Idx (succ μ)) :=
    R.test.yes p q fun z r ↦ i < f z ∧ T.edge r x i (f z)
  have mono {p r q s x i} (l : r ≤ p) (l' : s ≤ q) (e : On p q x i) : On r s x i :=
    R.test.mono l l' (fun _ _ _ y ↦ y) e
  have related {p q x i j} (ij : i < j) (e : On p q x i) (e' : On p q x j) : T.edge p x i j := by
    refine T.closed fun r hr ↦ ?_
    obtain ⟨z, w, hw, ⟨_, l⟩, jz, k⟩ := R.test.meet (mono hr le_rfl e) (mono hr le_rfl e')
    exact ⟨w, hw, T.tree ij jz l k⟩
  -- Two copies and an element x of J give the set of those ordinals which both copies put into the
  -- branch b_x. By the factorization at the second cardinal there are a condition v and an ordinal
  -- m such that each of these sets is unbounded if m belongs to it.
  obtain ⟨v, hv, m, high⟩ := exists_level ((h₂ _ (R.thin.prod R.thin inf)).add_closed
    (closed_pi fun _ ↦ R.cl)) ((prod_bound inf (prod_bound inf sa.le sa.le) few.le).trans_lt
      R.gap) reg (R.upper.trans (le_succ μ)) (c, Classical.arbitrary _)
    (fun v (p : R.X × R.X) (k : (Idx a × Idx a) × J) i ↦
      On v.1 (v.2 k.1.1, p.1) k.2 i ∧ On v.1 (v.2 k.1.2, p.2) k.2 i)
    fun l l' e ↦ ⟨mono l.1 ⟨l.2 _, l'.1⟩ e.1, mono l.1 ⟨l.2 _, l'.2⟩ e.2⟩
  -- Claim. Let m belong to the branches b_x of two copies. If i belongs to the first one and j > i
  -- to the second one, then i <_x j. Some l > j belongs to both of them, and so i and j both
  -- lie below l.
  have settled {r} (hr : r ≤ v) {p : R.X × R.X} {k k' x i j} (ij : i < j)
      (e : On r.1 (r.2 k, p.1) x m) (e' : On r.1 (r.2 k', p.2) x m) (a : On r.1 (r.2 k, p.1) x i)
      (b : On r.1 (r.2 k', p.2) x j) : ∃ s ≤ r.1, T.edge s x i j := by
    obtain ⟨s, hs, q, hq, l, jl, g, g'⟩ := high r hr p ((k, k'), x) m le_rfl ⟨e, e'⟩ j
    exact ⟨s.1, hs.1, T.tree ij jl (related (ij.trans jl) (mono hs.1 ⟨hs.2 _, hq.1⟩ a) g)
      (related jl (mono hs.1 ⟨hs.2 _, hq.2⟩ b) g')⟩
  -- We say that the copy k allows x at i if some extension of its condition puts both m and i into
  -- the branch b_x. The set L i consists of all x which are allowed by two different copies.
  let Allows (p : C) (i : Idx (succ μ)) (x : J) (k : Idx a) :=
    ∃ q ≤ v.2 k, ∃ l, On p (q, l) x m ∧ On p (q, l) x i
  let L (p : C) (i : Idx (succ μ)) (x : J) := ∃ k l, k ≠ l ∧ Allows p i x k ∧ Allows p i x l
  have allows {p r i x k} (l : r ≤ p) (e : Allows p i x k) : Allows r i x k := by
    obtain ⟨q, hq, y, e₁, e₂⟩ := e
    exact ⟨q, hq, y, mono l le_rfl e₁, mono l le_rfl e₂⟩
  have keep {p r i x} (l : r ≤ p) (e : L p i x) : L r i x := by
    obtain ⟨k, k', ne, e, e'⟩ := e
    exact ⟨k, k', ne, allows l e, allows l e'⟩
  refine ⟨v.1, hv.1, ⟨m, L, keep, fun q hq i mi ↦ ?_, ?_⟩⟩
  -- The list of pairs for i consists of (m,j) and (i,j), for some j as explained above. Towards a
  -- contradiction, suppose that there is no such j below q.
  · obtain ⟨w, hw, j, ij, k⟩ : ∃ r ≤ q, ∃ j, i < j ∧ ∀ t ≤ r, ∀ x, T.edge t x m j → T.edge t x i j →
        ∃ s ≤ t, L s i x := by
      by_contra! fail
      -- Every copy k allows some x at i which no extension puts into L i. We apply the assumption
      -- to j = f z. For every z which contains i we find an x with m <_x f z and i <_x f z, and the
      -- ultrafilter selects one x for almost every z.
      obtain ⟨b, _, k, l, ne, x, ⟨no, e⟩, _, e'⟩ := collide_cover ((h₁ _ R.thin).add_closed
        (closed_pi fun _ ↦ R.cl.mono R.gap.le)) sa.ge few (q, v.2)
        (fun b k x ↦ (∀ t ≤ b.1, ¬L t i x) ∧ Allows b.1 i x k)
        (fun l e ↦ ⟨fun t ht ↦ e.1 t (ht.trans l.1), allows l.1 e.2⟩) fun k b hb ↦ by
          obtain ⟨r, hr, s, hs, x, yes⟩ := R.test.select i J few
            (fun x z p ↦ i < f z ∧ T.edge p x m (f z) ∧ T.edge p x i (f z) ∧ ∀ t ≤ p, ¬L t i x)
            (fun x z _ _ l e ↦ ⟨e.1, T.mono l e.2.1, T.mono l e.2.2.1, fun t ht ↦
              e.2.2.2 t (ht.trans l)⟩) b.1 (fun z hz r hr ↦ by
                have lt := hf z ⟨i, hz⟩
                obtain ⟨p, hp, x, e₁, e₂, no⟩ := fail r (hr.trans hb.1) (f z) lt
                exact ⟨p, hp, x, lt, e₁, e₂, no⟩) (b.2 k, Classical.arbitrary R.X)
          obtain ⟨z, t, ht, ⟨_, _, _, no⟩, _⟩ := R.test.meet yes yes
          exact ⟨(t, b.2), ⟨ht.trans hr, le_rfl⟩, x, no, s.1, hs.1.trans (hb.2 k), s.2,
            R.test.mono ht le_rfl (fun _ _ _ a ↦ ⟨mi.trans a.1, a.2.1⟩) yes,
            R.test.mono ht le_rfl (fun _ _ _ a ↦ ⟨a.1, a.2.2.1⟩) yes⟩
      -- Two copies select the same x. But then x belongs to L i, a contradiction.
      exact no _ le_rfl ⟨k, l, ne, e, e'⟩
    refine ⟨w, hw, {(m, j), (i, j)}, ?_, fun t ht x a ↦
      k t ht x (a (m, j) (by simp)) (a (i, j) (by simp))⟩
    intro l hl
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact mi.trans ij
    exact ij
  -- Let x belong to L i and to L j. Let k be a copy which allows x at i. There are two copies which
  -- allow x at j, and so one of them, k', is different from k. By the claim it follows that i <_x
  -- j.
  rintro p i j x hp _ ij ⟨k, _, _, ⟨q, hq, y, e, e'⟩, _⟩ ⟨l, l', ne, b, b'⟩
  obtain ⟨k', kk', q', hq', y', g, g'⟩ : ∃ k', k ≠ k' ∧ Allows p j x k' := by
    by_cases eq : k = l
    · exact ⟨l', eq ▸ ne, b'⟩
    exact ⟨l, eq, b⟩
  obtain ⟨s, hs, rfl, rfl⟩ := exists_two_values kk' v.2 hq hq'
  exact T.closed fun r hr ↦ settled (r := (r, s)) ⟨hr.trans hp, hs⟩ (p := (y, y')) ij
    (mono hr le_rfl e) (mono hr le_rfl g) (mono hr le_rfl e') (mono hr le_rfl g')

/-! ### Partial orderings which are suitable at μ

We put together what we need at μ, for a partial ordering F. Then we define ranks in the ultrapower:
for every small set z of levels we choose a level f(z) above all of them, and a level x has the key
k and the rank n if, for almost every z, it is connected with f(z) by k and n. Two levels with the
same key and the same rank are both connected with some f(z), and so they contain related nodes with
labels in W_n. If there is no cofinal branch, then this can be avoided. So every condition of Q has
extensions which exclude the rank n at every high level. This contradicts the recursion of
SingularSuccessors/ExcludingRanks.
-/

namespace Posets
open Iterations NewCofinality
variable {F : Type u} [Preorder F]

/-- Say that F is suitable at μ if and only if μ is a singular strong limit cardinal, F preserves
the regularity of μ⁺ and has few names for short sequences, and for cofinally many a < μ there is a
generic ultrafilter at a. -/
structure IsSuitableAt (F : Type u) [Preorder F] (μ : Cardinal.{u}) : Prop where
  strong : μ.IsStrongLimit
  sing : μ.ord.cof < μ
  safe : PosetPreservesRegular F (succ μ)
  short : HasFewShortSequences F μ
  cuts : ∀ w < μ, ∃ a, w < a ∧ a < μ ∧ HasGenericUltrafilterAt μ a F

/-- If F is suitable at μ, then in V^F there are coherent choices for any fewer than μ tree-like
relations on μ⁺. -/
theorem IsSuitableAt.coherentChoices (h : IsSuitableAt F μ) :
    Iterations.CoherentChoicesAt F μ (succ μ) := by
  intro J small T c
  obtain ⟨a, wa, _, H⟩ := h.cuts _ small
  exact T.exists_coherent H wa c

/-- The theorem of Magidor and Shelah, for ranked trees. Let F be suitable at μ. If some condition
forces that any two levels of a ranked tree with cof μ many ranks and with fewer than μ keys are
connected, then the tree has a cofinal branch, below some condition. -/
theorem IsSuitableAt.someRankHasBranch (h : IsSuitableAt F μ) : SomeRankHasBranch F μ := by
  intro K V T few c₀ con
  -- Towards a contradiction, suppose that there is no cofinal branch. We fix a generic ultrafilter
  -- at a cardinal a which is larger than the number of keys and than cof μ.
  by_contra! no
  have free : T.tree.HasNoBranch := fun c v ↦ ⟨fun L ↦ (no c v).false L⟩
  obtain ⟨a, ka, aμ, t, ⟨R⟩, h₀, _⟩ := h.cuts _ (max_lt few h.sing)
  have cov := h₀ _ R.thin
  have small : #K < a := (le_max_left _ _).trans_lt ka
  have ranks : #(Idx μ.ord.cof) < a := (mk_ord_toType _).trans_lt ((le_max_right _ _).trans_lt ka)
  -- For a small set z of levels let f z be a level above all of them. Together with this
  -- ultrafilter we obtain the ranks of all levels.
  choose f hf using fun z : SmallSet μ (Idx (succ μ)) ↦ exists_strict_bound
    (isRegular_succ h.strong.aleph0_le) (z.property.trans_lt (lt_succ μ)) Subtype.val
  let read (c : F) (q : R.Q) (p : R.X) (k : K) (n : Idx μ.ord.cof) (x : Idx (succ μ)) :=
    R.test.yes c (q, p) fun z r ↦ T.read r k n x (f z)
  -- We apply the recursion to the second ordering of Q. All elements of Q are conditions.
  let H : SequenceClosedName μ.ord.cof (fun (_ : F) (_ : R.Q) ↦ True) := { R.names.R with
    true_mono := fun _ h ↦ h
    closed := fun A _ _ g c _ _ dec ↦ by
      obtain ⟨r, hr, q, hq⟩ := R.names.closed A ((mk_set_le A).trans_lt
        ((mk_ord_toType _).trans_lt (lt_succ _))) (fun i ↦ g i) c fun i j l ↦ dec i j l j.property
      exact ⟨r, hr, q, trivial, fun t ht i hi ↦ hq t ht ⟨i, hi⟩⟩ }
  refine not_all_ranks_excludable H h.strong h.sing h.short h.safe
    (fun n y c q ↦ ∀ r ≤ c, ∀ s ≤ q, ∀ p k, ¬read r s p k n y) ?_ (e₀ := Classical.arbitrary R.Q)
    (b₀ := c₀) trivial ?_ ?_
  -- What excludes a rank does so for every extension in the sense of V^F. Here we use that names
  -- can be corrected, and that the ultrafilter respects the second ordering.
  · intro n y c q r _ _ le ex c' hc s hs p k yes
    obtain ⟨s', hs', same⟩ :=
      R.names.patch (R.names.R.trans (R.names.ext hs) (R.names.R.mono hc le))
    exact ex c' hc s' hs' p k (R.soft same yes)
  -- The ranks which a condition q excludes at y are bounded. For if y belongs to z, then y is
  -- connected with f z, and the ultrafilter selects a key and a rank n which are right for almost
  -- every z. Then y also has all larger ranks.
  · intro c hc q _ _ y
    obtain ⟨r, hr, s, hs, ⟨k, n⟩, yes⟩ := R.test.select y (K × Idx μ.ord.cof)
      (prod_small cov.reg.aleph0_le small ranks)
      (fun l z r ↦ T.read r l.1 l.2 y (f z)) (fun _ _ _ _ l ↦ T.mono l) c (fun z hz r hr ↦ by
        obtain ⟨v, hv, k, n, e⟩ := con r (hr.trans hc) y (f z) (hf z ⟨y, hz⟩)
        exact ⟨v, hv, (k, n), e⟩) (q, Classical.arbitrary R.X)
    exact ⟨r, hr, n, fun t ht m nm ex ↦ ex t le_rfl s.1 hs.1 s.2 k
      (R.test.mono ht le_rfl (fun _ _ _ e ↦ T.up nm e) yes)⟩
  -- Fix a rank n. The nodes with labels in W_n form a tree without cofinal branches, and we use a
  -- generic ultrafilter at a cardinal above a and above the number of these labels in order to
  -- avoid that two levels contain related nodes. So we obtain extensions which exclude the rank n.
  intro c _ q _ _ n
  obtain ⟨a', aa, _, H'⟩ := h.cuts _ (max_lt (T.few n) aμ)
  obtain ⟨r, hr, l, next, le, ex⟩ := exists_pruning aμ.le cov
    (R.cl.mono R.gap.le) h.safe small (fun c q p k x ↦ read c q p k n x)
    (fun l l' l'' yes ↦ R.test.mono l ⟨l', l''⟩ (fun _ _ _ e ↦ e) yes)
    (fun c q p k x y xy yes yes' ↦ by
      obtain ⟨z, r, hr, e, e'⟩ := R.test.meet yes yes'
      obtain ⟨r', hr', u, hu, v, hv, e⟩ := T.pair xy e e'
      exact ⟨r', hr'.trans hr, ⟨u, hu⟩, ⟨v, hv⟩, e⟩)
    (canAvoid (free.restrict (T.labels n)) H' ((le_max_right _ _).trans aa.le)
      ((le_max_left _ _).trans_lt aa) h.safe) c q
  exact ⟨r, hr, l, next, fun k s _ x hx ↦ ⟨⟨s, le_rfl, trivial⟩, R.names.ext (le k s x hx)⟩, ex⟩

end Posets

end TreeProperty
