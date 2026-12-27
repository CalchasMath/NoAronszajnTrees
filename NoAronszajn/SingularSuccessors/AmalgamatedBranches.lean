module

public import NoAronszajn.BooleanExtensions.CoherentChoices
public import NoAronszajn.Forcing.KnasterAndFactoring
public import NoAronszajn.SingularSuccessors.ExcludingRanks

/-!
# A branch lemma for amalgamated products

Let μ be a singular strong limit cardinal, let T be a tree of height μ⁺ with levels of size at most
μ, and suppose that a further forcing adds a cofinal branch through T. Was the branch there before?
The following is standard: a forcing which is closed under descending sequences of length cof μ adds
no new cofinal branch through T. For otherwise, roughly speaking, we could split conditions cof μ
many times, each time into μ many, and we would find μ^{cof μ} > μ many different nodes on one level
of T.

Our situation is less comfortable. The tree lives in V^P, while the partial ordering E which adds
the branch is closed only as seen from a smaller model V^C. Both P and E project to C, and the
branch is given by pairs (p,e) such that the projection of p is below that of e; in other words, it
lives in the extension by the amalgamated product of P and E over C. In V^P there is no reason why
the quotient E/C should still be closed.

**The idea.** We carry out the construction in V^C, where the quotient E/C is closed, and we keep P
out of it as far as possible. What helps us is that P is centered over C. Every condition of P has
an index, and two conditions with the same index have a common extension over every condition of C
which is below both projections. The reader may think of Prikry forcing, where the index is the
stem; splitting arguments of this kind are familiar from the literature on the tree property at
successors of singular cardinals. So let us fix an index h. We say that a condition s of E *splits*
if some p in P with index h, together with two extensions of s, forces two incompatible nodes to be
on the branch.

Suppose now that every extension of s splits. How do we find μ many extensions such that the
difference between any two of them is never undone? One splitting after the other will not do, since
later conditions could agree again as far as P is concerned. Instead we build a comb. We choose a
sequence of splittings at higher and higher levels, always along one and the same condition t: the
i-th splitting consists of a node which t puts on the branch and of an incompatible node which is
put there by another extension r_i of s. For j > i the condition r_j agrees with t up to a node
above the i-th splitting. So r_i has left t at the i-th splitting, while r_j is still with t at this
place. Therefore r_i and r_j can never again put the same node on the branch, whatever extension of
p we take. These r_i are the alternatives we want.

How do we use them? A node on a given level y is put on the branch by a condition of P with some
index h', and it has some label v. There are at most μ such pairs (h',v), and we write the set of
these pairs as an increasing union of sets N_i of size less than μ, for i < cof μ. Let N_i and a
high level y be given. Different alternatives cannot provide the same pair (h',v) for the level y:
two conditions of P with the index h' are compatible, and so there would be a node which is put on
the branch by both alternatives. As N_i has fewer elements than there are alternatives, one of the
alternatives excludes all pairs in N_i. Now we apply the recursion of
SingularSuccessors/ExcludingRanks, where the rank of a level is the least i such that N_i contains
the pair for this level. It gives us a condition which excludes all pairs at a single level y, and
this is absurd, since the branch has a node on the level y. So not every extension of s can split.

It remains to find the branch in V^P. For every index h there is a condition of E in the generic
filter which does not split for h, or else conditions with the index h put nodes on the branch only
up to a certain level. The quotient E/C adds no new sequences of length μ, and so we can choose
these conditions and these levels in V^C, for all h at once. Then the nodes which are still put on
the branch are pairwise compatible, and they form a cofinal branch in V^P.

The hypothesis on P has two parts. First, P is centered over C by an index function with at most μ
values. Secondly, for the recursion we need that names for conditions with one and the same index
have a lower bound with this index. At the end of the chapter we verify this for the conditions of a
centered extension whose filters are sufficiently complete.

## Main definitions

* `Posets.Splitting`: what we remember of one splitting.
* `Posets.AmalgamatedBranch.IsActive`, `Posets.AmalgamatedBranch.Splits`: conditions with a fixed
  index put nodes on the branch on arbitrarily high levels, below a condition s of E; and s splits
  for this index.
* `Posets.CenteredByIndex.NamesHaveLowerBounds`: names for conditions of P with a fixed index have
  lower bounds with this index.
* `Posets.CenteredByIndex.pairsQuotient`: the quotient by C of the pairs (p,e) such that p has a
  fixed index, as a quotient which is closed for names of descending sequences.
* `Posets.ReturnData`: the hypotheses on the projection from E to C.

## Main results

* `Posets.AmalgamatedBranch.exists_splittings`: if a fixed index is active below s and every
  extension of s splits for it, then there is a sequence of length μ of names for splittings at
  increasing levels.
* `Posets.AmalgamatedBranch.incompatible`: two splittings which occur along the same condition can
  never again put the same node on the branch.
* `Posets.AmalgamatedBranch.exists_not_splits`: some extension of s does not split.
* `Posets.AmalgamatedBranch.exists_branch`: the branch lemma.
* `Centering.namesHaveLowerBounds`: the hypothesis on P holds for centered extensions with complete
  filters.
-/

@[expose] public section

open Cardinal Set Order TauCeti.Forcing
open scoped Classical
universe u
noncomputable section

namespace TreeProperty.Posets
open Iterations NewCofinality

/-! ### What we remember of a splitting

A splitting is recorded by a condition p of P, a condition of the other partial ordering which
leaves the common branch, a node up to which it agrees with this branch, and the two incompatible
nodes.
-/

section
variable {d : Cardinal.{u}} {P R V : Type u}

/-- What we remember of one splitting: a condition p of P, a condition of the other partial
ordering, a node up to which the latter agrees with the common branch, and two nodes, which will be
incompatible. -/
structure Splitting (P R : Type u) (d : Cardinal.{u}) (V : Type u) where
  p : P
  auxiliary : R
  anchor : TreeNode d V
  left : TreeNode d V
  right : TreeNode d V

end

/-! ### Branches in the extension by an amalgamated product

Now P is centered over C by an index function, and E projects to C. We consider a name, over the
amalgamated product of P and E over C, for a cofinal branch through a tree in V^P. We fix an index h
and a condition s of E. If conditions with index h put nodes on the branch on arbitrarily high
levels, and if every extension of s splits, then we find splittings on arbitrarily high levels, and
we can arrange them in a sequence of length μ. For the first of these two steps we use that
conditions with the same index are compatible: one of them reaches a high level, another one splits,
and a common extension does both.
-/

section
variable {d μ : Cardinal.{u}} {C P E J V X : Type u} [Preorder C] [Preorder P] [Preorder E]
    {ρ : Projection P C} {π : Projection E C}

namespace AmalgamatedBranch
variable {u : P} {b s r t : E} {h : J} {T : IncompatibleNodes P d V} (G : CenteredByIndex ρ J)
    (W : AmalgamatedBranch ρ π T u b)

/-- Two nodes which are put on the branch by the same pair are compatible. -/
theorem fits {p : P} {x y : TreeNode d V} (pu : p ≤ u) (sb : s ≤ b) (ps : ρ p ≤ π s)
    (X : W.read p s x) (Y : W.read p s y) : T.ForcesCompatible p x y :=
  fun _ l ↦ W.ok (l.trans pu) sb ((ρ.mono l).trans ps) (W.mono l le_rfl X) (W.mono l le_rfl Y)

/-- Say that the index h is active below s if and only if, below every extension of s, conditions
with the index h put nodes on the branch on arbitrarily high levels. -/
def IsActive (h : J) (s : E) :=
  ∀ r ≤ s, ∀ i : Idx d, ∃ t ≤ r, ∃ p ≤ u, G.tag p = h ∧ π t ≤ ρ p ∧ ∃ x, i < x.1 ∧ W.read p t x

/-- Say that the condition s splits for the index h if and only if some p with index h, together
with two extensions of s, puts two incompatible nodes on the branch. -/
def Splits (h : J) (s : E) :=
  ∃ p, G.tag p = h ∧ ∃ t ≤ s, ∃ r ≤ s, ρ p ≤ π t ∧ ρ p ≤ π r ∧
    ∃ x y, W.read p t x ∧ W.read p r y ∧ T.bad p x y

/-- Say that the splitting z occurs along t if and only if the condition t and the auxiliary
extension of s both put the node `anchor` on the branch, t puts the node `left` on it, and the
auxiliary condition puts the node `right` on it, where the last two nodes are incompatible. All this
is decided together with the condition z.p, which has the index h. -/
def Valid (h : J) (s t : E) (z : Splitting P E d V) :=
  z.p ≤ u ∧ G.tag z.p = h ∧ z.auxiliary ≤ s ∧ π t ≤ ρ z.p ∧ ρ z.p ≤ π z.auxiliary ∧
    W.read z.p t z.anchor ∧ W.read z.p z.auxiliary z.anchor ∧
    W.read z.p t z.left ∧ W.read z.p z.auxiliary z.right ∧ T.bad z.p z.left z.right

/-- If the index h is active below s and every extension of s splits for h, then below every r ≤ s
there is a splitting along some t ≤ r, where t and the auxiliary condition agree beyond any given
level. -/
theorem record (cof : W.IsActive G h s) (fork : ∀ r ≤ s, W.Splits G h r) (r : E) (hr : r ≤ s)
    (i : Idx d) : ∃ t ≤ r, ∃ z, i < z.anchor.1 ∧ W.Valid G h s t z := by
  -- We take a condition p with index h which puts a node z above the level i on the branch,
  -- together with some w ≤ r. By hypothesis w splits, as is witnessed by a condition q with index
  -- h.
  obtain ⟨w, hw, p, hp, e, wp, z, hz, a⟩ := cof r hr i
  obtain ⟨q, g, t, ht, l, hl, qt, ql, x, y, xr, yr, ban⟩ := fork w (hw.trans hr)
  -- As p and q have the same index, they have a common extension f. It forces the high node as
  -- well as the splitting.
  obtain ⟨f, fp, fq, ef, m⟩ :=
    G.meet (e.trans g.symm) (ρ q) (qt.trans ((π.mono ht).trans wp)) le_rfl
  obtain ⟨v, hv, k⟩ := π.lift t _ qt
  exact ⟨v, hv.trans (ht.trans hw), ⟨f, l, z, x, y⟩, hz, fp.trans hp, m.trans e,
    hl.trans (hw.trans hr),
    k.trans_eq ef.symm, ef.le.trans ql, W.mono fp (hv.trans ht) a, W.mono fp hl a,
    W.mono fq hv xr, W.mono fq le_rfl yr, T.keep fq ban⟩

/-- Let E preserve the regularity of d, and let μ < d. If the index h is active below s, and every
extension of s splits for h, then there are μ many E-names for splittings, below s, which occur
along the conditions that decide them, such that the anchor of each splitting is above both nodes of
every earlier one. -/
theorem exists_splittings (safe : PosetPreservesRegular E d) (few : μ < d) (cof : W.IsActive G h s)
    (fork : ∀ r ≤ s, W.Splits G h r) :
    ∃ f : Idx μ → ElementName E (Splitting P E d V),
      (∀ i r x, r ≤ s → (f i).read r x → W.Valid G h s r x) ∧
      ∀ i j, i < j → ∀ r x y, r ≤ s → (f i).read r x → (f j).read r y →
      max x.left.1 x.right.1 < y.anchor.1 := by
  refine high_sequence safe ((mk_ord_toType _).le.trans_lt few) s (fun z ↦ z.anchor.1)
    (fun z ↦ max z.left.1 z.right.1) (W.Valid G h s) ?_ (W.record G cof fork)
  rintro v w o l ⟨p, h, y, k, u, a, z, e, m, n⟩
  exact ⟨p, h, y, (π.mono l).trans k, u, W.mono le_rfl l a, z, W.mono le_rfl l e, m, n⟩

end AmalgamatedBranch

end

/-! ### Two splittings along one condition

We fix the index h and consider pairs (p,e) such that p has the index h and its projection is below
that of e. The following lemma is the reason for building a comb. Let two splittings along the same
condition t be given, the second one at a higher level. Then no node above both of them can be put
on the branch with an extension of the first alternative and with an extension of the second one.
For the second alternative agrees with t up to a node which is above the first splitting. So such a
node would lie above the node which t has chosen at the first splitting, as well as above the
incompatible node.
-/

section
variable {d : Cardinal.{u}} {C P E J V : Type u} [Preorder C] [Preorder P] [Preorder E]
    {ρ : Projection P C} {π : Projection E C}

namespace CenteredByIndex
variable (G : CenteredByIndex ρ J) (π : Projection E C) (h : J)

/-- The pairs (p,e) such that p has the index h and the projection of p is below the projection of
e. -/
abbrev Sheet := {x : P × E // G.tag x.1 = h ∧ ρ x.1 ≤ π x.2}

/-- The projection of such a pair to C. -/
def base : Projection (G.Sheet π h) C where
  toFun x := ρ x.val.1
  mono _ _ l := ρ.mono l.1
  lift x c l := by
    obtain ⟨q, hq, m, k⟩ := G.shift _ _ l
    exact ⟨⟨(q, x.val.2), k.trans x.2.1, m.le.trans (l.trans x.2.2)⟩, ⟨hq, le_rfl⟩, m.le⟩

end CenteredByIndex

namespace AmalgamatedBranch
variable {u : P} {b s t : E} {h : J} {T : IncompatibleNodes P d V} (G : CenteredByIndex ρ J)
    (W : AmalgamatedBranch ρ π T u b)

/-- The condition p, together with some extension of the second member of w, puts the node x on the
branch. Here p extends the first member of w. -/
def Possible (w : P × E) (p : P) (x : TreeNode d V) :=
  p ≤ w.1 ∧ ∃ r ≤ w.2, ρ p ≤ π r ∧ W.read p r x

/-- This remains true for extensions of p, and for larger pairs. -/
theorem Possible.mono {p q : P} {x : TreeNode d V} {w v : P × E} (e : W.Possible w p x) (pq : q ≤ p)
    (wv : w ≤ v) : W.Possible v q x := by
  obtain ⟨k, r, l, f, a⟩ := e
  exact ⟨(pq.trans k).trans wv.1, r, l.trans wv.2, (ρ.mono pq).trans f, W.mono pq le_rfl a⟩

/-- Let v and w be two splittings along the same condition t, where w agrees with t beyond the level
of the splitting v. Then no node above both of them can be put on the branch with extensions of both
auxiliary conditions. -/
theorem incompatible {p : P} {v w : Splitting P E d V} {x : TreeNode d V} (sb : s ≤ b) (ts : t ≤ s)
    (l : ρ p ≤ π t) (hv : W.Valid G h s t v) (hw : W.Valid G h s t w)
    (lt : max v.left.1 v.right.1 < w.anchor.1) (hi : w.anchor.1 < x.1)
    (ve : W.Possible (v.p, v.auxiliary) p x) (we : W.Possible (w.p, w.auxiliary) p x) : False := by
  obtain ⟨pu, _, vs, _, _, _, _, a, o, z⟩ := hv
  obtain ⟨_, _, ws, _, _, y, k, _⟩ := hw
  obtain ⟨pv, r, rv, g, u⟩ := ve
  obtain ⟨pw, q, qw, e, f⟩ := we
  have low := pv.trans pu
  -- On the side of t: the node chosen by t at the first splitting is compatible with the node up
  -- to which the second alternative agrees with t.
  have A := W.fits low (ts.trans sb) l (W.mono pv le_rfl a) (W.mono pw le_rfl y)
  -- On the side of the first alternative: the other node of the first splitting is compatible
  -- with x.
  have B := W.fits low (rv.trans (vs.trans sb)) g (W.mono pv rv o) u
  -- On the side of the second alternative: the node up to which it agrees with t is compatible
  -- with x.
  have D := W.fits low (qw.trans (ws.trans sb)) e (W.mono pw qw k) f
  -- So x lies above both nodes of the first splitting, although they are incompatible.
  obtain ⟨l₀, l₁⟩ := max_lt_iff.mp lt
  exact (A.lower (B.lower D (l₁.trans hi) hi) l₀ l₁) p le_rfl (T.keep pv z)

end AmalgamatedBranch

/-! ### The quotient of the pairs with a fixed index

We consider the pairs (p,e) such that p has the index h and its projection is below that of e. They
form a partial ordering over C. The quotient E/C is closed for names of descending sequences whose
length fits, and we want to have the same for the quotient of the pairs. For this we need lower
bounds in P. A sequence of conditions of P is given only by C-names, and so a lower bound extends
its members only as far as V^C is concerned: a condition c of C forces that x extends y if every
extension of x over c is compatible with y. The bound itself should again be a condition of P with
the same index.
-/

/-- The ordering of the quotient P/C as a C-name. The condition c forces that x extends y if and
only if every extension of x whose projection is below c is compatible with y. -/
def quotientOrder (ρ : Projection P C) : PosetName C P where
  le c x y := ∀ q ≤ x, ρ q ≤ c → ∃ r ≤ q, r ≤ y
  refl _ _ q hq _ := ⟨q, le_rfl, hq⟩
  trans h g q hq hr := by
    obtain ⟨r, l, k⟩ := h q hq hr
    obtain ⟨s, l', k'⟩ := g r k ((ρ.mono l).trans hr)
    exact ⟨s, l'.trans l, k'⟩
  mono l h q hq hr := h q hq (hr.trans l)
  dense h q hq hr := by
    obtain ⟨t, ht, k⟩ := h _ hr
    obtain ⟨q', l, l'⟩ := ρ.lift q t ht
    obtain ⟨r, hr, k⟩ := k q' (l.trans hq) l'
    exact ⟨r, hr.trans l, k⟩

/-- Suppose that p can put the node x on the branch with an extension of the pair v, that the
projection of p forces v to extend w, and that it is below the projection of the second member of w.
Then some extension of p can put x on the branch with an extension of w. -/
theorem AmalgamatedBranch.possible_along {δ : Cardinal.{u}} {u : P} {b : E}
    {T : IncompatibleNodes P d V} (W : AmalgamatedBranch ρ π T u b) (H : SequenceClosedQuotient δ π)
    {v w : P × E} {p : P} {x : TreeNode d V} (e : W.Possible v p x)
    (h₁ : (quotientOrder ρ).le (ρ p) v.1 w.1)
    (h₂ : H.le (ρ p) v.2 w.2) (val : ρ p ≤ π w.2) : ∃ q ≤ p, W.Possible w q x := by
  -- The node x is put on the branch by p together with an extension r of the second member of v. In
  -- the quotient r and the second member of w have a common extension. Then we extend p, such that
  -- it is below the first member of w and below the new condition of C.
  obtain ⟨k, r, l, g, a⟩ := e
  obtain ⟨c, hc, w', l₁, l₂, l₃⟩ := H.meet g val (H.trans (H.ext l) h₂)
  obtain ⟨p', pp, pc⟩ := ρ.lift p c hc
  obtain ⟨q, qp, m⟩ := h₁ p' (pp.trans k) (ρ.mono pp)
  exact ⟨q, qp.trans pp, m, w', l₂, (ρ.mono qp).trans (pc.trans l₃), W.mono (qp.trans pp) l₁ a⟩

/-- Say that P has lower bounds for names of conditions with a fixed index if and only if the
following holds. Let fewer than a names be given, and suppose that c forces their values to have the
index h and to belong to the quotient P/C. Then some r ≤ c forces a single condition of P with the
index h to be below all of them. -/
def CenteredByIndex.NamesHaveLowerBounds (G : CenteredByIndex ρ J) (a : Cardinal.{u}) : Prop :=
  ∀ (I : Type u) [Nonempty I], #I < a → ∀ (f : I → ElementName C P) (h : J) (c : C),
    (∀ i, ∀ r ≤ c, ∀ x, (f i).read r x → G.tag x = h ∧ ∃ t ≤ r, t ≤ ρ x) →
    ∃ r ≤ c, ∃ p, G.tag p = h ∧ r ≤ ρ p ∧
      ∀ t ≤ r, ∀ i y, (f i).read t y → (quotientOrder ρ).le t p y

/-- The quotient by C of the pairs (p,e) such that p has the index h and its projection is below
that of e. It is closed for names of descending sequences whose length fits, if this is true for E/C
and if P has lower bounds for names of conditions with a fixed index. -/
def CenteredByIndex.pairsQuotient {δ : Cardinal.{u}} (G : CenteredByIndex ρ J)
    (H : SequenceClosedQuotient δ π) (h : J) (cl : G.NamesHaveLowerBounds (succ δ)) :
    SequenceClosedQuotient δ (G.base π h) where
  le c x y := (quotientOrder ρ).le c x.val.1 y.val.1 ∧ H.le c x.val.2 y.val.2
  trans h g := ⟨(quotientOrder ρ).trans h.1 g.1, H.trans h.2 g.2⟩
  mono l h := ⟨(quotientOrder ρ).mono l h.1, H.mono l h.2⟩
  dense h := ⟨(quotientOrder ρ).dense fun r hr ↦ (h r hr).imp fun _ k ↦ ⟨k.1, k.2.1⟩,
    H.dense fun r hr ↦ (h r hr).imp fun _ k ↦ ⟨k.1, k.2.2⟩⟩
  ext l := ⟨fun q hq _ ↦ ⟨q, le_rfl, hq.trans l.1⟩, H.ext l.2⟩
  meet := by
    rintro c x y hx hy ⟨_, g⟩
    -- We take a common extension of the second members, in the sense of the quotient E/C. The first
    -- members have the same index h, and so they have a common extension over a given condition of
    -- C.
    obtain ⟨r, hr, w, wx, wy, rw'⟩ := H.meet (LE.le.trans hx x.2.2) (LE.le.trans hy y.2.2) g
    obtain ⟨p, l, l', e, m⟩ :=
      G.meet (p := x.val.1) (q := y.val.1) (x.2.1.trans y.2.1.symm) r (hr.trans hx) (hr.trans hy)
    exact ⟨r, hr, ⟨(p, w), m.trans x.2.1, e.le.trans rw'⟩, ⟨l, wx⟩, ⟨l', wy⟩, e.ge⟩
  closed := by
    rintro A lowA ⟨i₀, hi₀⟩ f c fit val dec
    -- First we take a lower bound q for the names of the second members, then a lower bound v for
    -- the names of the first members, which has the index h.
    obtain ⟨r, hr, q, rq, hq⟩ := H.closed A lowA ⟨i₀, hi₀⟩ (fun i ↦ (f i).map fun y ↦ y.val.2) c fit
      (by
        rintro i hi r l _ ⟨x, hx, rfl⟩
        obtain ⟨t, ht, k⟩ := val i hi r l x hx
        exact ⟨t, ht, LE.le.trans k x.2.2⟩) (by
        rintro i j l hj r hr _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
        exact (dec i j l hj r hr x y hx hy).2)
    have _ : Nonempty A := ⟨⟨i₀, hi₀⟩⟩
    obtain ⟨s, hs, v, tag, sv, hv⟩ := cl A ((mk_set_le A).trans_lt ((mk_ord_toType _).trans_lt
      (lt_succ _))) (fun i ↦ (f i).map fun y ↦ y.val.1) h r (by
        rintro i t l _ ⟨x, hx, rfl⟩
        exact ⟨x.2.1, val i i.property t (l.trans hr) x hx⟩)
    -- We extend v without changing its index, such that its projection is s. In this way we obtain
    -- a pair.
    obtain ⟨v', hv', e, tag'⟩ := G.shift v s sv
    exact ⟨s, hs.trans hr, ⟨(v', q), tag'.trans tag, e.le.trans (hs.trans rq)⟩, e.ge,
      fun t ht i hi y hy ↦ ⟨fun p hp ↦ hv t ht ⟨i, hi⟩ _ ⟨y, hy, rfl⟩ p (hp.trans hv'),
        hq t (ht.trans hs) i hi _ ⟨y, hy, rfl⟩⟩⟩

/-! ### Some condition does not split

We are given a name for a cofinal branch through a tree of height μ⁺ in V^P, over the amalgamated
product of P and E over C, and we fix an index h. To the quotient of the pairs with the index h we
apply the recursion of SingularSuccessors/ExcludingRanks, as explained in the introduction.
-/

/-- What we need about the projection from E to C in order to return from E. The cardinal μ is a
singular strong limit. The projection has a dense image, E preserves the regularity of μ⁺, and C
preserves the regularity of cofinally many cardinals below μ. The quotient E/C adds no new sequences
of length μ, and it is closed for names of descending sequences whose length fits cof μ. Finally, C
has few names for short sequences. -/
structure ReturnData (μ : Cardinal.{u}) (π : Projection E C) where
  strong : μ.IsStrongLimit
  sing : μ.ord.cof < μ
  onto : π.HasDenseImage
  safe : PosetPreservesRegular E (succ μ)
  heights : ∀ w < μ, ∃ θ, w < θ ∧ θ ≤ μ ∧ PosetPreservesRegular C θ
  quot : SequenceClosedQuotient μ.ord.cof π
  through : AddsNoSequences π (succ μ)
  short : HasFewShortSequences C μ

namespace AmalgamatedBranch
variable {μ : Cardinal.{u}} {u : P} {b s : E} {h : J} {T : IncompatibleNodes P (succ μ) V}
    {G : CenteredByIndex ρ J} (W : AmalgamatedBranch ρ π T u b) (K : ReturnData μ π)
    (cl : G.NamesHaveLowerBounds (succ μ.ord.cof)) (size : #J ≤ μ) (width : #V ≤ μ)
include K cl size width

/-- Some condition does not split. Suppose that there are at most μ indices and at most μ labels,
that E/C has the properties in `Posets.ReturnData`, that P has lower bounds for names of conditions
with a fixed index, and that the index h is active below s. Then some extension of s does not split
for h. -/
theorem exists_not_splits (sb : s ≤ b) (cof : W.IsActive G h s) : ∃ t ≤ s, ¬W.Splits G h t := by
  -- Towards a contradiction, suppose that every extension of s splits. We apply the recursion of
  -- SingularSuccessors/ExcludingRanks to the partial ordering of the pairs (p,e) with the index h.
  by_contra! fork
  let H := K.quot
  let H' := G.pairsQuotient H h cl
  have inf := K.strong.aleph0_le
  have sμ : #(Idx μ) = μ := mk_ord_toType μ
  have _ : Nonempty (Idx (succ μ)) := nonempty_ord_toType (isRegular_succ inf).pos.ne'
  -- The index h is active below s, and in particular there is a pair e₀ below s with this index.
  obtain ⟨t, ts, p₀, pu, tag₀, tp, _⟩ := cof _ le_rfl (Classical.arbitrary _)
  obtain ⟨q₀, qp, eq₀, tag₀'⟩ := G.shift p₀ (π t) tp
  let e₀ : G.Sheet π h := ⟨(q₀, t), tag₀'.trans tag₀, eq₀.le⟩
  -- There are at most μ many pairs (h',v) of an index and a label. We write the set of these pairs
  -- as an increasing union of sets N i of size less than μ, for i < cof μ.
  obtain ⟨N, Nm, Ns, Nc⟩ := exists_small_pieces inf (prod_bound inf size width)
  -- A pair x excludes the rank i at the level y if for no (h',v) in N i there is a condition p with
  -- the index h' such that it is dense below p that the node (y,v) can be put on the branch with an
  -- extension of x.
  let Ex (i : Idx μ.ord.cof) (y : Idx (succ μ)) (c : C) (x : G.Sheet π h) : Prop :=
    ∀ p ≤ u, ρ p ≤ c → ∀ v, (G.tag p, v) ∈ N i → ¬∀ q ≤ p, ∃ o ≤ q, W.Possible x.val o (y, v)
  refine not_all_ranks_excludable H'.toSequenceClosedName K.strong K.sing K.short
    (K.onto.safe K.safe) Ex ?_ (e₀ := e₀) (b₀ := G.base π h e₀) le_rfl ?_ ?_
  -- If a pair excludes the rank i, then so does every extension. For what can be put on the branch
  -- with an extension of a pair r can also be put on it with an extension of a weaker pair q.
  · intro i y c q r hq _ le ex p pu pc v hv dn
    refine ex p pu pc v hv fun q' hq' ↦ ?_
    obtain ⟨o, oq, po⟩ := dn q' hq'
    have oc := (ρ.mono (oq.trans hq')).trans pc
    obtain ⟨o', l, po'⟩ := W.possible_along H po (H'.mono oc le).1 (H'.mono oc le).2
      (oc.trans (LE.le.trans hq q.2.2))
    exact ⟨o', l.trans oq, po'⟩
  -- The ranks which a pair excludes at a level y are bounded: some extension of the pair puts a
  -- node (y,v) on the branch, together with a condition whose index is h', and (h',v) belongs to N
  -- i for all large i.
  · rintro c hc q hq ⟨st, le⟩ y
    obtain ⟨r₁, h₁, w', wq, wt, rw'⟩ := H.meet (LE.le.trans hq q.2.2) (LE.le.trans hc e₀.2.2) le
    obtain ⟨p₁, l₁, eq₁, _⟩ := G.shift q.val.1 r₁ (h₁.trans hq)
    obtain ⟨p₂, l₂, l₃⟩ := st p₁ l₁ (eq₁.le.trans h₁)
    have p₂u : p₂ ≤ u := l₃.trans (qp.trans pu)
    have low := (ρ.mono l₂).trans eq₁.le
    obtain ⟨o, op, r₀, rw₀, or, v, rd⟩ :=
      W.dense p₂ p₂u w' (wt.trans (ts.trans sb)) (low.trans rw') y
    obtain ⟨i₀, hi₀⟩ := Nc (G.tag o, v)
    refine ⟨ρ o, ((ρ.mono op).trans low).trans h₁, i₀, fun t ht z hz ex ↦ ?_⟩
    obtain ⟨o', l', eq', tag'⟩ := G.shift o t ht
    refine ex o' (l'.trans (op.trans p₂u)) eq'.le v (by rw [tag']; exact Nm hz hi₀)
      fun q' hq' ↦ ⟨q', le_rfl, ?_⟩
    have ho := hq'.trans l'
    exact ⟨ho.trans (op.trans (l₂.trans l₁)), r₀, rw₀.trans wq, (ρ.mono ho).trans or,
      W.mono ho le_rfl rd⟩
  -- It remains to find, for a given pair x and a rank i, a level and μ many names for extensions of
  -- x such that, for every higher level y, one of them excludes i at y. We take a condition e of E
  -- below the second member of x and below s. Since every condition splits, there is a sequence of
  -- names f k for splittings below e.
  rintro c hc x hx ⟨_, le⟩ i
  obtain ⟨r₀, h₀, w₀, w₀x, w₀t, rw₀⟩ :=
    H.meet (LE.le.trans hx x.2.2) (LE.le.trans hc e₀.2.2) le
  obtain ⟨e, ew, er⟩ := π.lift w₀ r₀ rw₀
  have ec : π e ≤ c := er.trans h₀
  have es : e ≤ s := ew.trans (w₀t.trans ts)
  obtain ⟨f, valid, order⟩ := W.exists_splittings G K.safe (lt_succ μ) (h := h) (s := e)
    (fun r hr ↦ cof r (hr.trans es)) fun r hr ↦ fork r (hr.trans es)
  -- The condition of the k-th splitting in P has the same index as the first member of x. So there
  -- is an E-name y k for a pair which extends x as well as the pair given by the k-th splitting.
  choose y hy using fun k : Idx μ ↦ ElementName.choose_below e (fun r (y : G.Sheet π h) ↦
    ∃ z, (f k).read r z ∧ y ≤ x ∧ y.val ≤ (z.p, z.auxiliary) ∧ π r ≤ G.base π h y) (fun r hr ↦ by
      obtain ⟨r', hr', z, hz⟩ := (f k).dense r
      obtain ⟨_, tag, aux, le₁, le₂, _⟩ := valid k r' z (hr'.trans hr) hz
      obtain ⟨p, px, pz, eq, tag'⟩ := G.meet (x.2.1.trans tag.symm) (π r')
        (((π.mono (hr'.trans hr)).trans ec).trans hx) le₁
      exact ⟨r', hr', ⟨(p, z.auxiliary), tag'.trans x.2.1, eq.le.trans (le₁.trans le₂)⟩, z, hz,
        ⟨px, aux.trans (ew.trans w₀x)⟩, ⟨pz, le_rfl⟩, eq.ge⟩)
    fun l ⟨z, hz, l₁, l₂, l₃⟩ ↦ ⟨z, (f k).mono l hz, l₁, l₂, (π.mono l).trans l₃⟩
  -- We decide a level l above the nodes `anchor` of all splittings. And since E adds no new
  -- sequences of length μ to V^C, some condition e₂ fixes C-names `next k` with the same values as
  -- the y k. These are the extensions which we want.
  obtain ⟨n, above⟩ := exists_name_above K.safe (sμ.trans_lt (lt_succ μ))
    fun k ↦ (f k).map fun z ↦ z.anchor.1
  obtain ⟨e₁, h₁, l, hl⟩ := n.dense e
  obtain ⟨e₂, h₂, next, same⟩ := K.through _ _ (sμ.trans_lt (lt_succ μ)) y e₁
  have e₂e := h₂.trans h₁
  refine ⟨π e₂, (π.mono e₂e).trans ec, l, next, fun k c' hc' y' hy' ↦ ?_, fun j lj v hv ↦ ?_⟩
  · obtain ⟨r, hr, rc⟩ := π.lift e₂ c' hc'
    obtain ⟨r', hr', y'', hy''⟩ := (y k).dense r
    have rc' := (π.mono hr').trans rc
    obtain rfl := same k r' (hr'.trans hr) y'' y' hy'' ((next k).mono rc' hy')
    obtain ⟨_, _, yx, _, v⟩ := hy k r' ((hr'.trans hr).trans e₂e) y'' hy''
    exact ⟨⟨π r', rc', v⟩, H'.ext yx⟩
  -- Let j be a level above l. The size of N i is less than some cardinal θ ≤ μ which is preserved
  -- by C, and we consider θ many of these extensions. Suppose that none of them excludes the rank i
  -- at j. Then for each of them there is an element of N i which witnesses this. As θ is still
  -- regular in V^C, two different ones have the same witness (h',v).
  by_contra! no
  obtain ⟨θ, few, θμ, reg⟩ := K.heights _ (Ns i)
  obtain ⟨m⟩ := (Cardinal.le_def (Idx θ) (Idx μ)).mp (by rwa [mk_ord_toType, mk_ord_toType])
  obtain ⟨c', hc', k, k', ne, z, ⟨x₁, hx₁, p₁, pu₁, tg₁, pc₁, dn₁⟩,
      x₂, hx₂, p₂, _, tg₂, pc₂, dn₂⟩ :=
    Pigeonhole.exists_equal_values (toCompletion C) reg few v
      (fun c' k (z : N i) ↦ ∃ x', (next (m k)).read c' x' ∧ ∃ p ≤ u, G.tag p = z.val.1 ∧ c' ≤ ρ p ∧
        ∀ q ≤ p, ρ q ≤ c' → ∃ o ≤ q, W.Possible x'.val o (j, z.val.2))
      (fun l ⟨x', hx', p, pu, tg, pc, dn⟩ ↦ ⟨x', (next _).mono l hx', p, pu, tg, l.trans pc,
        fun q hq hr ↦ dn q hq (hr.trans l)⟩) fun k q hq ↦ by
          obtain ⟨s', hs', x', hx', ex⟩ := no q hq (m k)
          simp only [Ex] at ex
          push Not at ex
          obtain ⟨p, pu, ps, v, hv, dn⟩ := ex
          exact ⟨ρ p, ps.trans hs', ⟨_, hv⟩, x', (next _).mono ps hx', p, pu, rfl, le_rfl,
            fun q hq _ ↦ dn q hq⟩
  -- The two conditions p₁ and p₂ which belong to them have the same index h', and so they have a
  -- common extension p. Let r₂ be a condition of E, over a condition of C below c', which decides
  -- the two splittings.
  obtain ⟨p, pp₁, pp₂, pc, _⟩ := G.meet (tg₁.trans tg₂.symm) c' pc₁ pc₂
  obtain ⟨r, hr, rc⟩ := π.lift e₂ c' (hc'.trans hv)
  obtain ⟨r₁, l₁, y₁, hy₁⟩ := (y (m k)).dense r
  obtain ⟨r₂, l₂, y₂, hy₂⟩ := (y (m k')).dense r₁
  have hy₁ := (y (m k)).mono l₂ hy₁
  have r₂e := (l₂.trans l₁).trans hr
  have r₂c := (π.mono (l₂.trans l₁)).trans rc
  obtain rfl := same _ r₂ r₂e _ _ hy₁ ((next _).mono r₂c hx₁)
  obtain rfl := same _ r₂ r₂e _ _ hy₂ ((next _).mono r₂c hx₂)
  have r₂e := r₂e.trans e₂e
  obtain ⟨z₁, hz₁, _, yz₁, _⟩ := hy _ r₂ r₂e _ hy₁
  obtain ⟨z₂, hz₂, _, yz₂, _⟩ := hy _ r₂ r₂e _ hy₂
  -- Below p the same node (j,v) can be put on the branch with an extension of the one and of the
  -- other pair. But both splittings occur along r₂, below the level j, a contradiction.
  obtain ⟨o, op, or, _⟩ := G.shift p (π r₂) (r₂c.trans pc.ge)
  obtain ⟨o₁, l₃, po₁⟩ := dn₁ o (op.trans pp₁) (or.le.trans r₂c)
  obtain ⟨o₂, l₄, po₂⟩ := dn₂ o₁ ((l₃.trans op).trans pp₂) (((ρ.mono l₃).trans or.le).trans r₂c)
  have low : ρ o₂ ≤ π r₂ := (ρ.mono (l₄.trans l₃)).trans or.le
  have po₁ := po₁.mono W l₄ yz₁
  have po₂ := po₂.mono W le_rfl yz₂
  have high {k z} (hz : (f k).read r₂ z) : z.anchor.1 < j :=
    (above k r₂ _ l ⟨z, hz, rfl⟩ (n.mono (((l₂.trans l₁).trans hr).trans h₂) hl)).trans lj
  have eb := es.trans sb
  have v₁ := valid _ r₂ z₁ r₂e hz₁
  have v₂ := valid _ r₂ z₂ r₂e hz₂
  rcases lt_or_gt_of_ne (m.injective.ne ne) with lt | lt
  · exact W.incompatible G eb r₂e low v₁ v₂ (order _ _ lt r₂ _ _ r₂e hz₁ hz₂) (high hz₂) po₁ po₂
  exact W.incompatible G eb r₂e low v₂ v₁ (order _ _ lt r₂ _ _ r₂e hz₂ hz₁) (high hz₁) po₂ po₁

/-! ### The branch belongs to V^P

For every index h we now have a dense set of conditions e of E of the following kind: either e does
not split for h, or conditions with the index h do not put any nodes above a certain level on the
branch. There are at most μ many indices. Since E adds no new sequences of length μ to V^C, some
condition of E fixes suitable C-names for all indices at the same time, and we find a level i above
all levels which occur. Then the nodes which are put on the branch by the remaining conditions are
pairwise compatible: given two of them, we go to the level i, and there we see an index for which
nothing splits. So they form a cofinal branch in V^P.
-/

/-- Under the same assumptions there is, for every index h, an E-name for a pair consisting of a
condition e in the generic filter and a level i, such that either e does not split for h, or no
condition with the index h puts a node above i on the branch, together with an extension of e. -/
theorem exists_resolution (h : J) : ∃ f : ElementName E (E × Idx (succ μ)), ∀ s ≤ b, ∀ z,
    f.read s z → s ≤ z.1 ∧ (¬W.Splits G h z.1 ∨ ∀ r ≤ z.1, ∀ p ≤ u, G.tag p = h → π r ≤ ρ p →
      ∀ x, z.2 < x.1 → ¬W.read p r x) := by
  refine ElementName.choose_below b _ (fun s sb ↦ ?_) fun l a ↦ ⟨l.trans a.1, a.2⟩
  -- If the index h is active below s, then some extension of s does not split. Otherwise the nodes
  -- which are put on the branch by conditions with the index h are bounded, below some extension of
  -- s.
  by_cases act : W.IsActive G h s
  · obtain ⟨t, ts, g⟩ := W.exists_not_splits K cl size width sb act
    -- The bound is immaterial in the nonsplitting case.
    obtain ⟨i⟩ := nonempty_ord_toType (isRegular_succ K.strong.aleph0_le).pos.ne'
    exact ⟨t, ts, (t, i), le_rfl, .inl g⟩
  unfold IsActive at act
  push Not at act
  obtain ⟨t, ts, i, g⟩ := act
  exact ⟨t, ts, (t, i), le_rfl, .inr g⟩

include W in
/-- The branch lemma. Suppose that there are at most μ indices and at most μ labels, that E/C has
the properties in `Posets.ReturnData`, and that P has lower bounds for names of conditions with a
fixed index. Let the projection of b be below that of u. Then a name for a cofinal branch through T,
over the amalgamated product of P and E over C and below the pair (u,b), gives a cofinal branch in
V^P, below some extension of u. -/
theorem exists_branch (live : π b ≤ ρ u) : ∃ q ≤ u, Nonempty (BranchName T q) := by
  -- For every index h we have an E-name for a pair as in the last lemma. Since E adds no new
  -- sequences of length μ to V^C, some condition s fixes C-names g h with the same values, for all
  -- h.
  choose f hf using W.exists_resolution (G := G) K cl size width
  have small := size.trans_lt (lt_succ _)
  obtain ⟨s, sb, g, k⟩ := K.through _ _ small f b
  -- There are at most μ many indices, and C preserves the regularity of μ⁺. So there is a level i
  -- above all levels which occur in these pairs, and we find an extension q of u whose projection
  -- decides i.
  obtain ⟨n, higher⟩ := exists_name_above (K.onto.safe K.safe) small (fun h ↦ (g h).map Prod.snd)
  obtain ⟨c, cs, i, ci⟩ := n.dense (π s)
  obtain ⟨q, qu, cq, _⟩ := G.shift u c (cs.trans ((π.mono sb).trans live))
  -- Let the branch in V^P consist of all nodes which are put on the given branch by some r ≤ s in E
  -- whose projection is above the projection of p.
  let R (p : P) (x : TreeNode (succ μ) V) := ∃ r ≤ s, ρ p ≤ π r ∧ W.read p r x
  refine ⟨q, qu, ⟨R, ?_, ?_, ?_⟩⟩
  · rintro _ _ _ l ⟨r, rs, p, a⟩
    exact ⟨r, rs, (ρ.mono l).trans p, W.mono l le_rfl a⟩
  -- It has a node on every level.
  · intro p pq j
    obtain ⟨w, wp, r, rs, k, y, g⟩ :=
      W.dense p (pq.trans qu) s sb ((ρ.mono pq).trans (cq.le.trans cs)) j
    exact ⟨w, wp, y, r, rs, k, g⟩
  -- Towards a contradiction, suppose that two nodes x and y are put on the branch by v and by w,
  -- and that p forces them to be incompatible. We extend p to a condition l which puts a node of
  -- the level i on the branch, and let h be its index.
  rintro p x y pq ⟨v, vs, pv, vx⟩ ⟨w, ws, pw, wy⟩ bad
  obtain ⟨l, lp, r, rs, lr, j, hj⟩ :=
    W.dense p (pq.trans qu) s sb ((ρ.mono pq).trans (cq.le.trans cs)) i
  let h := G.tag l
  obtain ⟨a, al, z, az⟩ := (g h).dense (ρ l)
  have bound :=
    higher h a _ i ⟨z, az, rfl⟩ (n.mono (al.trans ((ρ.mono (lp.trans pq)).trans cq.le)) ci)
  -- Let z be the value of g h below the projection of l. Every condition of E below s over this
  -- projection has an extension below z.1.
  have realize (t : E) (ts : t ≤ s) (d : C) (da : d ≤ a) (dt : d ≤ π t) :
      ∃ m ≤ t, π m ≤ d ∧ m ≤ z.1 ∧ (¬W.Splits G h z.1 ∨ ∀ r ≤ z.1, ∀ p ≤ u, G.tag p = h →
        π r ≤ ρ p → ∀ x, z.2 < x.1 → ¬W.read p r x) := by
    obtain ⟨o, ot, l⟩ := π.lift t d dt
    obtain ⟨m, mo, j, read⟩ := (f h).dense o
    have md := (π.mono mo).trans l
    have ms := mo.trans (ot.trans ts)
    obtain rfl := k h m ms j z read ((g h).mono (md.trans da) az)
    exact ⟨m, mo.trans ot, md, hf h m (ms.trans sb) j read⟩
  obtain ⟨t, tr, ta, tz, no|lo⟩ := realize r rs a le_rfl (al.trans lr)
  -- Suppose first that z.1 does not split for h. We may take extensions of v and of w below z.1,
  -- and a common extension of l and of the projections with the same index. Then z.1 splits, a
  -- contradiction.
  · obtain ⟨v', v'v, va, vz, _⟩ := realize v vs a le_rfl (al.trans ((ρ.mono lp).trans pv))
    obtain ⟨w', w'w, wv, wz, _⟩ := realize w ws _ va (va.trans (al.trans ((ρ.mono lp).trans pw)))
    obtain ⟨o, ol, g, k⟩ := G.shift l _ (wv.trans (va.trans al))
    exact no ⟨o, k, v', vz, w', wz, g.le.trans wv, g.le, x, y,
      W.mono (ol.trans lp) v'v vx, W.mono (ol.trans lp) w'w wy, T.keep (ol.trans lp) bad⟩
  -- Otherwise conditions with the index h do not put a node of the level i on the branch below z.1,
  -- although l does so.
  exact lo t tz l (lp.trans (pq.trans qu)) rfl (ta.trans al) (i, j) bound (W.mono le_rfl tr hj)

end AmalgamatedBranch

end

/-! ### The conditions of a centered extension

Let B be the completion of W, and let C be centered over B by filters which are complete. We verify
the hypothesis about lower bounds for the conditions of C over W, where the index of a condition is
its filter.
-/

/-- If the filters are a-complete, then fewer than a names for conditions with a fixed filter have a
lower bound with this filter. -/
theorem _root_.TreeProperty.Centering.namesHaveLowerBounds {B C T W : Type u}
    [CompleteBooleanAlgebra B] [CompleteBooleanAlgebra C] [Preorder W] (F : Centering B C T)
    (m : CompletionMap W B) {a : Cardinal.{u}} (complete : F.IsComplete a) :
    (F.centeredByFilter m).NamesHaveLowerBounds a := by
  intro I _ few f h c val
  -- The values of the names belong to the filter h, and so this filter contains a lower bound x.
  have inside {w i y} (hw : w ≤ c) (hy : (f i).read w y) : m w ≤ F.filterValue h y.x :=
    m.le_of_forall_le_exists_le fun v hv ↦ by
      obtain ⟨tag, t, ht, l⟩ := val i v (hv.trans hw) y ((f i).mono hv hy)
      exact ⟨t, ht, tag ▸ (m.monotone l).trans y.checked⟩
  obtain ⟨x, hx, low⟩ := F.exists_lower_bound_of_names m complete few (fun i ↦ (f i).map (·.x))
    (t := h) (c := c) fun i w hw _ ⟨y, hy, e⟩ ↦ e ▸ inside hw hy
  -- Let q extend the lower bound over a condition t which decides the i-th name to be y. Then q is
  -- below y as far as t is concerned.
  refine ⟨c, le_rfl, ⟨c, x, h, hx⟩, rfl, le_rfl, fun t ht i y hy q hq hr ↦ ?_⟩
  obtain ⟨_, t', ht', l⟩ := val i q.root (hr.trans ht) y ((f i).mono hr hy)
  refine ⟨⟨t', F.hom (m t') ⊓ q.x, q.tag, ?_⟩, ⟨ht', inf_le_right⟩, l,
    (inf_le_inf_left _ hq.2).trans (low t' (ht'.trans (hr.trans ht)) i y.x
      ⟨y, (f i).mono (ht'.trans hr) hy, rfl⟩)⟩
  rw [F.cut]
  exact le_inf le_rfl ((m.monotone ht').trans q.checked)

end TreeProperty.Posets
