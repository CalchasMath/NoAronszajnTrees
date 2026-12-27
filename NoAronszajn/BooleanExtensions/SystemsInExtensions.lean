module

public import NoAronszajn.BooleanExtensions.CenteredExtensions
public import NoAronszajn.Forcing.BranchLemmas

/-!
# Trees in the opinion of the filters

Let C be centered over B by few filters, and suppose that in V^B every tree of height d with small
levels has a cofinal branch. Is this still true in V^C? Let a tree in V^C be given. In V^B we ask
each of the filters F_t for its opinion, and we obtain a relation for each t: the node x is related
to y if the statement "x is below y" belongs to F_t. The nodes which are related to a given one are
comparable, as in a tree. But such a relation need not be the ordering of a tree. It may happen that
F_t does not contain any statement of the form "x is below y", for a given node y and a given lower
level. All we know is that for every y and every lower level at least one of the filters provides a
predecessor. In other words, what we see in V^B is not a tree but a system in the sense of Magidor
and Shelah, with one relation for each filter.

So even if we care only about trees we have to know something about systems in V^B, namely the *tree
property for systems* at (κ,d): every system of height d, with levels of size at most κ and with
fewer than κ relations, has a cofinal branch along one of its relations.

**The idea.** Let there be fewer than κ filters. By hypothesis the system in V^B has a cofinal
branch along the relation of some filter F_t, and as the levels are smaller than d, one label v
occurs on it cofinally often. What have we achieved? There are cofinally many levels such that the
nodes with the label v on these levels are pairwise related, but only in the opinion of a single
filter. This is not a branch in V^C, for a generic filter for C need not have anything to do with
F_t. It takes a second principle to finish the argument, and this is the subject of the next
chapter.

## Main definitions

* `Centering.opinions`: a tree of V^C in the opinion of the filters, as a tree in V^B in the weak
  sense of `TreeName`.
* `Centering.filterSystem`: the system in V^B with one relation for each filter.

## Main results

* `Centering.exists_line_in_filter`: a tree in V^C has a cofinal branch with a constant label in the
  opinion of one filter.
-/

@[expose] public section

open Cardinal Set Order TauCeti.Forcing
universe u
noncomputable section

namespace TreeProperty
open Posets StageMaps

/-! ### The tree in the opinion of the filters

We fix a tree S in V^C, below an element p of C, and we think of the statements which are true if p
is. The opinions of all filters together form a tree in V^B, in the weak sense of `TreeName`, where
a node need not have predecessors on all lower levels. Its nodes are the pairs of a filter and a
node of S. Two such nodes can be related only if they have the same filter. It is convenient to
regard this tree as a name over a partial ordering E which projects to W, where B is the completion
of W.
-/

namespace Centering
variable {B C T W E : Type u} [CompleteBooleanAlgebra B] [CompleteBooleanAlgebra C] [Preorder W]
    [Preorder E] {τ d : Cardinal.{u}} (F : Centering B C T) (m : CompletionMap W B)

/-- The tree S in the opinion of the filters, as an E-name. The labels are the pairs of a filter and
a label of S. A node is below another one if they have the same filter t, and if t contains the
statement that the one node is below the other in S. -/
def opinions (π : Projection E W) {p : C} (S : BooleanTree C τ d p) :
    TreeName E (T × Idx τ) d where
  edge e x y := x.2.1 = y.2.1 ∧ F.InFilter m π e x.2.1 (S.edge (x.1, x.2.2) (y.1, y.2.2))
  mono l h := ⟨h.1, h.2.mono l⟩
  trans h k := ⟨h.1.trans k.1, (h.2.inf (h.1 ▸ k.2)).up (S.trans _ _ _)⟩
  compare l h k := by
    have e := h.1.trans k.1.symm
    exact ⟨e, (h.2.inf (e ▸ k.2)).up (S.compare _ _ _ l)⟩

/-! ### The system in the smaller model

We define a system in V^B whose relations are the filters. The nodes x and y are related by t if the
filter t contains the statement that x is below y. A node belongs to the system if the statement
that it is a node of S is not zero in the quotient C/B; the value of this is the projection to B.
Below the projection of p every level has such a node.
-/

variable {p : C} (S : BooleanTree C τ d p)

/-- The system in V^B which belongs to a tree S in V^C below p; here W is a partial ordering with
completion B, and q₀ is a condition of W below the projection of p. The relations are the filters,
and x is related to y by t if the filter t contains the statement "x is below y". -/
def filterSystem {q₀ : W} (h₀ : m q₀ ≤ projection F.hom p) : SystemName W τ d T where
  root := q₀
  present q x := m q ≤ projection F.hom (S.present x)
  R q t x y := F.InFilter m (.refl W) q t (S.edge x y)
  keep l h := (m.monotone l).trans h
  mono l h := h.mono l
  level q hq i := by
    have h := (m.monotone hq).trans h₀
    rw [← S.level i, (projection_le_iff F.hom).l_iSup] at h
    exact exists_le_component m _ h
  -- If a node y is seen by some filter, then for every lower level some filter sees a predecessor.
  pred {q i y} l h := by
    have h : m q ≤ ⨆ v, ⨆ t, F.filterValue t (S.edge (i, v) y) := by
      rw [← F.projection_iSup]
      exact h.trans ((projection_le_iff F.hom).monotone_l (S.pred i y l))
    obtain ⟨r, rq, v, k⟩ := exists_le_component m _ h
    obtain ⟨w, wr, t, a⟩ := exists_le_component m _ k
    exact ⟨w, wr.trans rq, t, v, a⟩
  trans h k := (h.inf k).up (S.trans _ _ _)
  tree {q t x y z} h k := by
    refine ⟨fun l ↦ by_contra fun ne ↦ ?_, fun l ↦ (h.inf k).up (S.compare _ _ _ l)⟩
    have b := (h.inf k).up (S.unique _ _ _ l ne).le
    rw [InFilter, F.zero] at b
    exact m.ne_bot _ (le_bot_iff.mp b)

/-! ### One filter and one label

A cofinal branch of this system may use many labels. But the levels have size at most τ < d, so one
label occurs cofinally often. Together with the tree property for systems in V^B we obtain the main
result of the chapter.
-/

/-- Let B be the completion of W, and let C be centered over B by fewer than τ filters, where ℵ₀ ≤ τ
< d and d is regular. Let W preserve the regularity of d and have the tree property for systems at
(τ,d). Let S be a tree of height d in V^C with levels of size at most τ, below some p ≠ 0. Then S in
the opinion of the filters has a cofinal branch with a constant label in V^W, below some condition.
The label consists of a filter and a label of S. -/
theorem exists_line_in_filter (width : ℵ₀ ≤ τ) (small : #T < τ) (high : τ < d)
    (safe : PosetPreservesRegular W d) (systems : TreePropertyForSystems W τ d) (np : p ≠ ⊥) :
    ∃ w l, Nonempty ((F.opinions m (.refl W) S).Line w l) := by
  -- We work below the projection of p, where S gives a system.
  obtain ⟨q, l⟩ := m.exists_le (projection_ne_bot F.hom np)
  obtain ⟨r, _, t, ⟨A⟩⟩ := systems T small (F.filterSystem m S l)
  -- The nodes on the branch reach arbitrarily high levels, and any two of them lie below a common
  -- one. So one label occurs cofinally often.
  obtain ⟨w, _, L⟩ := (F.opinions m (.refl W) S).exists_line safe
    (prod_small (width.trans high.le) (small.trans high) ((mk_ord_toType τ).trans_lt high)) (c := r)
    (fun s x ↦ x.2.1 = t ∧ A.live s (x.1, x.2.2)) (fun l h ↦ ⟨h.1, A.mono l h.2⟩)
    (fun s hs i ↦ by
      obtain ⟨u, hu, x, ix, a⟩ := A.high s hs i
      exact ⟨u, hu, (x.1, t, x.2), ix, rfl, a⟩) fun {s x y} hs ⟨ex, a⟩ ⟨ey, b⟩ ↦ by
      obtain ⟨u, hu, z, f, g⟩ := A.joint a b
      exact ⟨u, hu, (z.1, t, z.2), ⟨ex, ex ▸ f⟩, ey, ey ▸ g⟩
  exact ⟨w, L⟩

end Centering

end TreeProperty
