module

public import NoAronszajn.BooleanExtensions.GoodLimits
public import NoAronszajn.SingularSuccessors.NarrowSystems

/-!
# Trees in an inverse limit

Let μ be a singular cardinal. We are given an inverse system of extensions of V^B whose length is
the cofinality of μ, and each of its stages is centered over B by fewer than μ filters. Let S be a
tree of height μ⁺ in the extension by the inverse limit, whose levels have size at most μ. How do we
find a cofinal branch through S?

For a single stage we would look at S in the opinion of the filters, as in
BooleanExtensions/SystemsInExtensions. This is a tree in V^B, in the weak sense of `TreeName`, whose
nodes are pairs of a filter and a node of S: two such pairs are related if they have the same
filter, and if this filter contains the statement that the one node is below the other. The inverse
limit is centered over B as well, by all the filters of all stages together. But there may be μ many
of these, and then the theorem on centered extensions does not apply. So we have to find a single
stage whose filters are enough for cofinally many levels.

**The idea.** This is what the first step in the argument of Magidor and Shelah is good for. In
their argument the labels are divided into cof μ many sets of size less than μ, and one shows that
for cofinally many levels a single set is enough. We divide the filters as well. If a relation
between two nodes of S has a nonzero value in the inverse limit, then this is seen at some stage.
The rank of the relation has to be at least as large as this stage, and the label of the lower node
has to belong to the set of labels of this rank. For a fixed rank there are fewer than μ filters and
fewer than μ labels. Their number need not be bounded below μ when the rank grows, but this was
allowed for in `SomeRankHasBranch`.

Two things could go wrong. First, we must show that any two levels x < z are connected by some rank,
and connected means that some node on the level x is below some node on the level z. This is a join,
taken in the inverse limit, and joins of threads are not computed at each coordinate separately: at
a fixed stage a we obtain the correct value only if we compute the join at all later stages, and
project the results to a. So we proceed in this way. The key consists of a filter of a starting
stage a, at which the given condition p is visible, and of a later stage s; two levels are connected
if the filter contains the projection to a of what has been computed at s.

Secondly, suppose that two levels x < y are both connected with a level z. We want related nodes on
x and y. For this it is not enough to know that there are nodes u, v on x and y, each of which is
below some node on z, since these upper nodes may be different. We choose the upper node in advance:
it is the first node of S on the level z, in a fixed enumeration. Then u and v are below the same
node, and so they are related.

The upshot is `Centering.exists_line_in_limit_filter`: if some rank has a cofinal branch in V^E, for
a partial ordering E which projects to a partial ordering W with completion B, then in V^E there are
one filter of the inverse limit and one label v, such that cofinally many of the nodes with the
label v are pairwise related, as far as this filter is concerned. The way from the opinion of a
filter to a cofinal branch in the inverse limit itself leads through
BooleanExtensions/CoherentChoices and SingularSuccessors/AmalgamatedBranches.

## Main definitions

* `Centering.belowFirstNode`: a node lies below the first node on a level of the tree.

## Main results

* `Centering.exists_line_in_limit_filter`: in the opinion of one filter of the inverse limit,
  cofinally many nodes with the same label are pairwise related.
-/

@[expose] public section

open Cardinal Set Order TauCeti.Forcing
open scoped Classical
universe u
noncomputable section

namespace TreeProperty
open Posets

namespace Centering
section
variable {C : Type u} [CompleteBooleanAlgebra C] {τ d : Cardinal.{u}} {p : C}
    (S : BooleanTree C τ d p)

/-! ### The first node of a level

Given a level z, let us choose the first node of S on it. Every node has predecessors on all lower
levels. So for x < z it is forced that some node on the level x is below the chosen node on z. If
this is so for x and for y, where x < y < z, then the two nodes on x and y are related, since they
are below one and the same node.
-/

/-- The first node on the level z has the label a.1, and the node (x,a.2) is below it. -/
def belowFirstNode (x z : Idx d) (a : Idx τ × Idx τ) : C :=
  firstPart (fun v ↦ S.present (z, v)) a.1 ⊓ S.edge (x, a.2) (z, a.1)

/-- It is forced by p that some node on the level x is below the first node on the level z. -/
theorem iSup_belowFirstNode {x z : Idx d} (l : x < z) : (⨆ a, belowFirstNode S x z a) = p := by
  refine le_antisymm (iSup_le fun _ ↦ inf_le_right.trans (S.edge_le _ _)) ?_
  refine ((S.level z).symm.trans (firstPart_sup _).symm).le.trans (iSup_le fun v ↦ ?_)
  have h := (firstPart_le (fun w ↦ S.present (z, w)) v).trans (S.pred x (z, v) l)
  refine (inf_eq_left.mpr h).ge.trans ?_
  rw [inf_iSup_eq]
  exact iSup_le fun u ↦ le_iSup (belowFirstNode S x z) (v, u)

/-- Let x < y. If a node on x and a node on y are both below the first node on the level z, then
they are related. -/
theorem related_of_belowFirstNode {x y : Idx d} (z : Idx d) (l : x < y) (a b : Idx τ × Idx τ) :
    belowFirstNode S x z a ⊓ belowFirstNode S y z b ≤ S.edge (x, a.2) (y, b.2) := by
  obtain ⟨u, a⟩ := a
  obtain ⟨v, b⟩ := b
  rcases eq_or_ne u v with rfl | ne
  · exact (inf_le_inf inf_le_right inf_le_right).trans (S.compare (x, a) (y, b) (z, u) l)
  exact (inf_le_inf inf_le_left inf_le_left).trans
    ((firstPart_single (fun (_ : PUnit) v ↦ S.present (z, v)) ⟨⟩ u v ne).le.trans bot_le)

end

/-! ### One filter and one label

We come to the theorem about inverse limits. A nonzero condition p in the limit is visible at some
stage a, and we start there. The keys are the pairs of a filter of this stage and a later stage s.
At the stage s we form the join of all possibilities for a node on x below the chosen node on z,
where the label of the former belongs to the rank n. Two levels are connected by the key and by the
rank n ≥ s if the projection of this join to a belongs to the filter. The formula for joins of
threads tells us that the join over all s is the correct value at the stage a. Therefore every
condition which forces p to be visible at the stage a forces x and z to be connected.

Now suppose that x < y are both connected with z by the same key and the same rank. Both connections
are then seen at the stage s, together. If the projection to a of an element at the stage s belongs
to some filter at a, then the projection of this element to B belongs to the generic filter, and so
the element itself belongs to some filter at s. So both connections belong to a common filter of the
stage s. By our choice of the upper node there are related nodes on the levels x and y.
-/

section
open InverseLimits StageMaps
variable {B W E I : Type u} [CompleteBooleanAlgebra B] [Preorder W] [Preorder E] [SemilatticeSup I]
    {κ μ : Cardinal.{u}} {D : I → Type u} [∀ i, CompleteBooleanAlgebra (D i)]
    {R : InverseSystem κ D} {K : ∀ i, CompleteLatticeHom B (D i)}

/-- Let r s be a stage above r a. If a filter of the stage r a contains the projection of y to this
stage, then the projection of y to B belongs to the generic filter; more exactly, the value of the
first statement is at most the second element. -/
theorem CenteredStages.filterValue_back_le {Q : Type u} (G : CenteredStages R K Q) {a s : Q}
    (e : G.r a ≤ G.r s) (k : G.T a) (y : D (G.r s)) :
    (G.H a).filterValue k (R.back e y) ≤ projection (G.H s).hom y := by
  refine ((G.H a).filterValue_le_projection k _).trans ((projection_le_iff _ _ _).mpr ?_)
  rw [G.fixed a, G.fixed s, ← G.agrees e]
  exact OrderHomClass.mono _ ((projection_le_iff _).le_u_l y)

/-- Let μ be infinite and cof μ < κ ≤ μ, and let S be a tree of height μ⁺ in the inverse limit, with
levels of size at most μ, below some nonzero p. Suppose that each of the cof μ many stages is
centered over B by fewer than μ filters, that B is the completion of W and E projects to W with a
dense image, and that in V^E some rank has a cofinal branch. Then the tree S in the opinion of the
filters of the limit has a cofinal branch in V^E with a constant label, below some condition. The
label consists of one filter and one label of S. -/
theorem exists_line_in_limit_filter (G : CenteredStages R K (Idx μ.ord.cof))
    (m : CompletionMap W B) {π : Projection E W} (onto : π.HasDenseImage) (inf : ℵ₀ ≤ μ)
    (sing : μ.ord.cof < κ) (κμ : κ ≤ μ) (sizes : ∀ s, #(G.T s) < μ)
    (ranked : SomeRankHasBranch E μ) {p : InverseLimit R} (pos : p ≠ ⊥)
    (S : BooleanTree (InverseLimit R) μ (succ μ) p) :
    ∃ e l, Nonempty ((G.limit.opinions m π S).Line e l) := by
  have cinf := (isRegular_cof (isSuccLimit_ord inf)).aleph0_le
  have ce : #(Idx μ.ord.cof) < μ := (mk_ord_toType _).trans_lt (sing.trans_le κμ)
  -- We write the set of labels as an increasing union of sets N n of size less than μ.
  obtain ⟨N, Nm, Ns, Nc⟩ := exists_small_pieces inf (mk_ord_toType μ).le
  -- We choose a stage a at which p is visible. The join of all possibilities for a node on x below
  -- the first node on z, with a label of rank n, is computed at the stage r s. Then we ask whether
  -- a filter of the stage a contains the projection to a of this join.
  obtain ⟨a, visible⟩ := seen_at R G.r G.cofinal pos
  let joined (s n : Idx μ.ord.cof) (x z : Idx (succ μ)) : D (G.r s) :=
    ⨆ u : {u : Idx μ × Idx μ // u.2 ∈ N n}, (belowFirstNode S x z u).val (G.r s)
  have joined_mono {s n m x z} (l : n ≤ m) : joined s n x z ≤ joined s m x z :=
    iSup_le fun u ↦ le_iSup_of_le ⟨u.val, Nm l u.property⟩ le_rfl
  let value (k : G.T a × Idx μ.ord.cof) (n : Idx μ.ord.cof) (x z : Idx (succ μ)) : B :=
    ⨆ e : G.r a ≤ G.r k.2, (G.H a).filterValue k.1 (R.back e (joined k.2 n x z))
  let U : RankedTree E μ (G.T a × Idx μ.ord.cof) ((Σ s, G.T s) × Idx μ) := {
    tree := G.limit.opinions m π S
    labels := fun n ↦ {l | l.1.1 ≤ n ∧ l.2 ∈ N n}
    few := fun n ↦ by
      -- The number of filters of rank n is the sum of fewer than cof μ many cardinals below μ.
      let g (l : {l : (Σ s, G.T s) × Idx μ | l.1.1 ≤ n ∧ l.2 ∈ N n}) : (Σ s : Iic n, G.T s) × N n :=
        (⟨⟨l.val.1.1, l.property.1⟩, l.val.1.2⟩, ⟨l.val.2, l.property.2⟩)
      have inj : Function.Injective g := by
        rintro ⟨⟨⟨s, t⟩, u⟩, h⟩ ⟨⟨⟨s', t'⟩, u'⟩, h'⟩ e
        simp only [g, Prod.mk.injEq, Sigma.mk.injEq, Subtype.mk.injEq] at e
        obtain ⟨⟨rfl, e⟩, rfl⟩ := e
        rw [eq_of_heq e]
      have short := card_Iic_lt cinf n
      refine (mk_le_of_injective inj).trans_lt (prod_small inf ?_ (Ns n))
      rw [mk_sigma]
      exact (sum_le_mk_mul_iSup _).trans_lt (mul_lt_of_lt inf (short.trans (sing.trans_le κμ))
        (Cardinal.iSup_lt_of_lt_cof_ord short fun s ↦ sizes s))
    read := fun e k n x z ↦ k.2 ≤ n ∧ m (π e) ≤ value k n x z
    mono := fun l h ↦ ⟨h.1, (m.monotone (π.mono l)).trans h.2⟩
    up := fun l h ↦ ⟨h.1.trans l, h.2.trans (iSup_mono fun _ ↦ (G.H a).mono _
      (OrderHomClass.mono _ (joined_mono l)))⟩
    pair := fun {e k n x y z} l h h' ↦ by
      -- Both connections are seen at the stage s of the key, and there the join over all labels is
      -- decided by a condition below e.
      have le : m (π e) ≤ ⨆ u : {u : Idx μ × Idx μ // u.2 ∈ N n} × {u : Idx μ × Idx μ // u.2 ∈ N n},
          ⨆ t, (G.H k.2).filterValue t ((belowFirstNode S x z u.1).val (G.r k.2) ⊓
            (belowFirstNode S y z u.2).val (G.r k.2)) := by
        refine (le_inf h.2 h'.2).trans ?_
        rw [iSup_inf_eq]
        refine iSup_le fun e ↦ ?_
        rw [inf_iSup_eq]
        refine iSup_le fun _ ↦ ?_
        rw [← (G.H a).inf, ← map_inf]
        refine (G.filterValue_back_le e k.1 _).trans ?_
        rw [iSup_inf_iSup, (G.H k.2).projection_iSup]
      obtain ⟨q, hq, ⟨u, v⟩, le⟩ := π.exists_le_component m le
      obtain ⟨q', hq', t, le⟩ := π.exists_le_component m le
      exact ⟨q', hq'.trans hq, (⟨k.2, t⟩, u.val.2), ⟨h.1, u.property⟩, (⟨k.2, t⟩, v.val.2),
        ⟨h.1, v.property⟩, rfl, le.trans ((G.H k.2).mono t
          (related_of_belowFirstNode S z l u.val v.val (G.r k.2)))⟩ }
  -- By the formula for joins of threads, the value of p at the stage a is the join of the
  -- projections of what is computed at the later stages, and the homomorphisms of the system
  -- respect the join over all ranks n. So below a condition which forces p to be visible at the
  -- stage a any two levels are connected.
  obtain ⟨w₀, hw₀⟩ := m.exists_le (projection_ne_bot (G.H a).hom visible)
  obtain ⟨e₀, he₀⟩ := onto w₀
  obtain ⟨e, l, L⟩ := ranked _ _ U (prod_small inf (sizes a) ce) e₀ fun e he x z l ↦ by
    have le : m (π e) ≤ ⨆ s, ⨆ n, ⨆ e : G.r a ≤ G.r s, ⨆ t,
        (G.H a).filterValue t (R.back e (joined s n x z)) := by
      refine ((m.monotone ((π.mono he).trans he₀)).trans hw₀).trans ?_
      have eq := eval_iSup R G.r G.cofinal (belowFirstNode S x z) (G.r a)
      rw [iSup_belowFirstNode S l] at eq
      rw [eq, (projection_le_iff (G.H a).hom).l_iSup]
      refine iSup_mono fun s ↦ ?_
      rw [(projection_le_iff (G.H a).hom).l_iSup, iSup_comm]
      refine iSup_mono fun e ↦ ?_
      have split : ⨆ u, (belowFirstNode S x z u).val (G.r s) = ⨆ n, joined s n x z :=
        le_antisymm (iSup_le fun u ↦ by
          obtain ⟨n, hn⟩ := Nc u.2
          exact le_iSup_of_le n (le_iSup_of_le ⟨u, hn⟩ le_rfl))
          (iSup_le fun n ↦ iSup_le fun u ↦ le_iSup_of_le u.val le_rfl)
      rw [split, R.small e _ ((mk_ord_toType _).trans_lt sing), (G.H a).projection_iSup]
    obtain ⟨e₁, h₁, s, le⟩ := π.exists_le_component m le
    obtain ⟨e₂, h₂, n, le⟩ := π.exists_le_component m le
    obtain ⟨e₃, h₃, ar, le⟩ := π.exists_le_component m le
    obtain ⟨e₄, h₄, t, le⟩ := π.exists_le_component m le
    exact ⟨e₄, h₄.trans (h₃.trans (h₂.trans h₁)), (t, s), max s n, le_max_left _ _,
      le.trans (le_iSup_of_le ar ((G.H a).mono t (OrderHomClass.mono _
        (joined_mono (le_max_right _ _)))))⟩
  exact ⟨e, l, L⟩

end

end Centering

end TreeProperty
