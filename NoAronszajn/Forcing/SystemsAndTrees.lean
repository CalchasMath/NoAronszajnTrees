module

public import NoAronszajn.Forcing.ChainConditions

/-!
# Systems, trees, and their branches

Let d be a regular cardinal. For many different partial orderings P we want to show that in V^P all
trees of height d with small levels have cofinal branches. These trees belong to V^P and not to the
ground model, so we have to work with names for them. What is the most convenient form of such a
name? This chapter gives the answer.

It is useful to be a little more general. A system, in the sense of Magidor and Shelah, has levels
and nodes like a tree, but there may be several relations between the nodes. Each relation behaves
like the ordering of a tree: two nodes below a common one are comparable. On the other hand we only
ask that a node has, on every lower level, a predecessor in one of the relations. A tree is a system
with one relation, and a branch through a system is a cofinal branch through one of its relations.
Why do we need systems? Suppose that C is centered over B by few filters, which means that the
quotient C/B is the union of few filters. Then a tree in V^C becomes a system in V^B, with one
relation for each filter. This will be an important way to pass the tree property from one algebra
to another.

**The idea.** For the comparison of V^P with a further extension V^F we need much less information
about a tree. In order to know whether there is a cofinal branch it is enough to know which pairs of
nodes are incompatible, in the sense that no node lies above both of them. So we keep only this
relation, which is called `Posets.IncompatibleNodes`. A branch is then a choice of one node on every
level such that no two of the chosen nodes are incompatible (`Posets.BranchName`). The advantage of
this notion is that it is easily carried along a projection: if F projects to P, then this relation
for a P-name can be read over F (`Posets.Projection.pull`).

The notion which we shall use from now on is `TreePropertyForSystems P κ d`. It says that in V^P
every system of height d, whose levels have size at most κ and which has fewer than κ relations, has
a cofinal branch through one of its relations. This is the form in which the tree property will be
passed from one partial ordering to another.

For a complete Boolean algebra B there is another form of a name for a tree: we are given the
Boolean values of the statements that x is a node and that x is below y (`Posets.BooleanTree`). In
most arguments we look at such a tree only below some element p of B. So we ask that the values are
at most p, and that p forces the axioms of a tree. If P is dense in B, then such a tree has
incompatible pairs of nodes in the above sense, and so we know what a branch of it is. The
connection with the statement that all trees in V^B have cofinal branches is made in
BooleanModels/Goodness.

**A warning on terminology.** The tree property for systems should not be confused with the strong
tree property of the literature, which is a statement about trees of functions on P_κ(λ). Our
property is about systems of height d, and about nothing else.

## Main definitions

* `Posets.SystemName`: a name, below some condition, for a system of height d whose levels are
  indexed by μ.
* `SystemBranch`: a name for a cofinal branch through one of its relations.
* `TreePropertyForSystems`: the tree property for systems.
* `event`: the Boolean value of a property of conditions.
* `Posets.Projection`: a projection between partial orderings.
* `Posets.IncompatibleNodes` and `Posets.BranchName`: the incompatible pairs of nodes of a tree, and
  a cofinal branch which avoids them.
* `Posets.BooleanTree`: a Boolean valued tree of height d whose levels are indexed by μ, below an
  element p of the algebra.

## Main results

* `event_iff`: a condition forces that some condition in the generic filter has a certain property
  if and only if this property holds densely below the condition.
-/

@[expose] public section

open Cardinal Set Order TauCeti.Forcing
universe u v
noncomputable section

namespace TreeProperty

/-! ### Names for systems

A condition p may decide that a node belongs to the system, or that two nodes are related. The
structure `SystemName` lists those properties of the forcing relation which our proofs use, and no
more. Where an axiom says that something exists, it has to be found below densely many conditions.
Often a system is given only below some condition. So a name has a `root`, and we do not ask that
other conditions force that the levels are nonempty. At the end of the section we define the tree
property for systems.
-/

namespace Posets

/-- A node of a tree of height d: a level and an element of a given set V. -/
abbrev TreeNode (d : Cardinal.{u}) (V : Type u) := Idx d × V

/-- A node of a tree of height d whose levels are indexed by μ. -/
abbrev SystemNode (μ d : Cardinal.{u}) := TreeNode d (Idx μ)

/-- The axiom of a tree. Two nodes x and y are as they have to be below a common node: if they are
on the same level they are equal, and if x is on the lower level then R x y. -/
def AreComparable {μ d : Cardinal.{u}} (R : SystemNode μ d → SystemNode μ d → Prop)
    (x y : SystemNode μ d) : Prop :=
  (x.1 = y.1 → x = y) ∧ (x.1 < y.1 → R x y)

/-- A name, below the condition `root`, for a system of height d whose levels are indexed by μ, with
one relation for each element of J. We read `present p x` as "p decides that the node x belongs to
the system", and R p j x y as "p decides that x lies below y in the relation j". If J has only one
element, then this is a name for a tree of height d with levels of size at most μ. -/
structure SystemName (P : Type u) [Preorder P] (μ d : Cardinal.{u}) (J : Type u) where
  root : P
  present : P → SystemNode μ d → Prop
  R : P → J → SystemNode μ d → SystemNode μ d → Prop
  /-- On every level there is a node. It is decided by an extension of any given condition below the
  root. -/
  level : ∀ p ≤ root, ∀ i, ∃ q ≤ p, ∃ v, present q (i, v)
  /-- Decisions are kept by extensions. -/
  keep : ∀ {p q x}, q ≤ p → present p x → present q x
  /-- On every lower level a node has a predecessor in one of the relations. -/
  pred : ∀ {p i y}, i < y.1 → present p y → ∃ q ≤ p, ∃ j v, R q j (i, v) y
  mono : ∀ {p q j x y}, q ≤ p → R p j x y → R q j x y
  trans : ∀ {p j x y z}, R p j x y → R p j y z → R p j x z
  /-- Two nodes below a common node are comparable, and equal if they are on the same level. -/
  tree : ∀ {p j x y z}, R p j x z → R p j y z → AreComparable (R p j) x y

end Posets

/-- A name, below the condition `root`, for a cofinal branch through the relation j of a system. We
use the weak form in which branches are usually found: there are nodes of the branch on cofinally
many levels, and any two of them have a common node above them. We read `live q x` as "q decides
that the node x belongs to the branch". -/
structure SystemBranch {P J : Type u} [Preorder P] {μ d : Cardinal.{u}}
    (T : Posets.SystemName P μ d J) (root : P) (j : J) where
  live : P → Posets.SystemNode μ d → Prop
  mono : ∀ {q r x}, r ≤ q → live q x → live r x
  /-- The branch has nodes above every given level. -/
  high : ∀ r ≤ root, ∀ i, ∃ s ≤ r, ∃ x, i < x.1 ∧ live s x
  /-- Two nodes of the branch have a common node above them, which is decided by some extension. -/
  joint : ∀ {q x y}, live q x → live q y → ∃ r ≤ q, ∃ z, T.R r j x z ∧ T.R r j y z

/-- Say that the tree property for systems holds at (κ,d) in V^P if and only if every name for a
system of height d with levels of size at most κ and with fewer than κ relations has, below some
extension of its root, a cofinal branch along one of the relations. Note that the levels may have
size κ, while the number of relations is less than κ. -/
def TreePropertyForSystems (P : Type u) [Preorder P] (κ d : Cardinal.{u}) :=
  ∀ (J : Type u), #J < κ → ∀ T : Posets.SystemName P κ d J,
    ∃ q ≤ T.root, ∃ j, Nonempty (SystemBranch T q j)

/-! ### The Boolean value of a property of conditions

Let A be a property of conditions which is kept by extensions. Then `event b A` is the Boolean value
of the statement that some condition in the generic filter has the property A. A condition p forces
this statement if and only if A holds densely below p (`event_iff`). This is how we pass from
conditions to Boolean values.
-/

section
variable {P : Type u} [Preorder P] {B : Type v} [CompleteBooleanAlgebra B] (b : CompletionMap P B)

/-- If a condition q lies below a join of elements of B, then some extension of q lies below one of
these elements. -/
theorem exists_le_component {I : Sort*} {q : P} (f : I → B) (h : b q ≤ ⨆ i, f i) :
    ∃ r ≤ q, ∃ i, b r ≤ f i := by
  classical
  have some : ∃ i, b q ⊓ f i ≠ ⊥ := by
    by_contra! all
    apply b.inf_ne_bot_of_le h
    rw [inf_iSup_eq]
    exact iSup_eq_bot.mpr all
  obtain ⟨i, hi⟩ := some
  obtain ⟨r, hr, hri⟩ := b.exists_le_apply_le_of_inf_ne_bot hi
  exact ⟨r, hr, i, hri⟩

/-- The Boolean value of the statement that some condition in the generic filter has the property A.
-/
noncomputable def event (A : P → Prop) : B := ⨆ p : {p // A p}, b p.val

/-- A condition with the property A forces the event of A. -/
theorem event_of {A : P → Prop} {p : P} (hp : A p) : b p ≤ event b A :=
  le_iSup (fun x : {x // A x} ↦ b x.val) ⟨p, hp⟩

/-- Let A be kept by extensions. A condition p forces the event of A if and only if A holds at
densely many conditions below p. -/
theorem event_iff (A : P → Prop) (stable : ∀ {p q}, q ≤ p → A p → A q) (p : P) :
    b p ≤ event b A ↔ ∀ q ≤ p, ∃ r ≤ q, A r := by
  constructor
  · intro h q hq
    obtain ⟨s, hs, i, hi⟩ :=
      exists_le_component b (fun x : {x // A x} ↦ b x.val) ((b.monotone hq).trans h)
    obtain ⟨r, hr, k⟩ := b.inf_ne_bot_iff.mp (b.inf_ne_bot_of_le hi)
    exact ⟨r, hr.trans hs, stable k i.property⟩
  intro d
  apply b.le_of_forall_le_exists_le
  intro q hq
  obtain ⟨s, hs, e⟩ := d q hq
  exact ⟨s, hs, event_of b e⟩

/-- A weaker property has a larger event. -/
theorem event_mono {A D : P → Prop} (sub : ∀ p, A p → D p) : event b A ≤ event b D :=
  iSup_le fun i ↦ event_of b (sub _ i.property)

/-- Let R and S be kept by extensions. If every condition which has both properties has an extension
below v, then the meet of the two events lies below v. -/
theorem event_pair {R S : P → Prop} {v : B}
    (mr : ∀ {p q}, q ≤ p → R p → R q) (ms : ∀ {p q}, q ≤ p → S p → S q)
    (good : ∀ p, R p → S p → ∃ q ≤ p, b q ≤ v) : event b R ⊓ event b S ≤ v := by
  apply b.le_of_forall_le_imp_le
  intro p hp
  apply b.le_of_forall_le_exists_le
  intro q hq
  obtain ⟨s, hs, h⟩ := (event_iff b R mr p).mp (hp.trans inf_le_left) q hq
  obtain ⟨r, hr, k⟩ := (event_iff b S ms p).mp (hp.trans inf_le_right) s (hs.trans hq)
  obtain ⟨w, hw, e⟩ := good r (mr hr h) k
  exact ⟨w, hw.trans (hr.trans hs), e⟩

end

/-! ### Projections, and incompatible nodes

A projection from F to P is a monotone map π such that every extension of π f has an extension of
the form π g, where g extends f. So we may think of V^F as an extension of V^P, and names over P can
be read over F. We also introduce the incompatible pairs of nodes and the corresponding notion of a
branch.
-/

namespace Posets
variable {d : Cardinal.{u}} {P V F : Type u} [Preorder P] [Preorder F]

/-- The information about a P-name for a tree of height d which we keep. We read `bad p x y` as "p
forces that the nodes x and y are incompatible", that is, that no node lies above both of them. -/
structure IncompatibleNodes (P : Type u) [Preorder P] (d : Cardinal.{u}) (V : Type u) where
  bad : P → TreeNode d V → TreeNode d V → Prop
  keep : ∀ {p r x y}, r ≤ p → bad p x y → bad r x y
  /-- Different nodes of one level are incompatible. -/
  distinct : ∀ p i x y, x ≠ y → bad p (i, x) (i, y)
  /-- If x and y are incompatible and z is on a higher level, then z cannot lie above both of them:
  some extension forces that z is incompatible with x or with y. -/
  split : ∀ {p x y z}, x.1 < z.1 → y.1 < z.1 → bad p x y → ∃ r ≤ p, bad r x z ∨ bad r y z

/-- A name, below the condition p, for a cofinal branch. It is given by one node on every level such
that no two of these nodes are incompatible. We read `read q x` as "q decides that the node x
belongs to the branch". -/
structure BranchName (T : IncompatibleNodes P d V) (p : P) where
  read : P → TreeNode d V → Prop
  mono : ∀ {q r x}, r ≤ q → read q x → read r x
  dense : ∀ q ≤ p, ∀ i, ∃ r ≤ q, ∃ v, read r (i, v)
  ok : ∀ {q x y}, q ≤ p → read q x → read q y → ¬ T.bad q x y

namespace IncompatibleNodes
variable {T : IncompatibleNodes P d V} {x y z : TreeNode d V} {p : P}

/-- The condition p forces that the nodes x and y are compatible. -/
def ForcesCompatible (T : IncompatibleNodes P d V) (p : P) (x y : TreeNode d V) : Prop :=
  ∀ q ≤ p, ¬T.bad q x y

/-- Two nodes which are compatible with a node on a higher level are compatible with each other. -/
theorem ForcesCompatible.lower (h : T.ForcesCompatible p x z) (g : T.ForcesCompatible p y z)
    (l : x.1 < z.1) (r : y.1 < z.1) : T.ForcesCompatible p x y := by
  intro q hq bad
  obtain ⟨v, le, a|b⟩ := T.split l r bad
  · exact h v (le.trans hq) a
  exact g v (le.trans hq) b

end IncompatibleNodes

/-- Say that a monotone function from F to P is a projection if and only if every extension p of the
image of f lies above the image of some extension g of f. Note that the image need not be dense in
P; see `Projection.HasDenseImage` in Forcing/NamesAndQuotients. -/
structure Projection (F P : Type u) [Preorder F] [Preorder P] where
  toFun : F → P
  mono : Monotone toFun
  lift : ∀ f p, p ≤ toFun f → ∃ g ≤ f, toFun g ≤ p

/-- A projection is used as a function. -/
instance : CoeFun (Projection F P) (fun _ ↦ F → P) := ⟨Projection.toFun⟩

/-- A tree in V^P, as a tree in V^F: the information is read along the projection. -/
def Projection.pull (π : Projection F P) (T : IncompatibleNodes P d V) :
    IncompatibleNodes F d V where
  bad f := T.bad (π f)
  keep h k := T.keep (π.mono h) k
  distinct _ := T.distinct _
  split := by
    intro p x y z a b k
    obtain ⟨t, ht, g⟩ := T.split a b k
    obtain ⟨v, hv, le⟩ := π.lift p _ ht
    exact ⟨v, hv, g.imp (T.keep le) (T.keep le)⟩

namespace SystemName
variable {μ : Cardinal.{u}} {J : Type u} (T : SystemName P μ d J)

/-- The incompatible pairs of nodes in the relation j. A condition forces that x and y are
incompatible if none of its extensions decides that some node lies above both of them. -/
def incompatibleNodes (j : J) : IncompatibleNodes P d (Idx μ) where
  bad p x y := ∀ q ≤ p, ∀ z, T.R q j x z → ¬T.R q j y z
  keep l h _ r := h _ (r.trans l)
  distinct _ _ _ _ ne _ _ _ e f := ne (congrArg Prod.snd ((T.tree e f).1 rfl))
  split := by
    intro p x y z xz yz bad
    by_contra! no
    obtain ⟨q, hq, w, e, f⟩ := (no p le_rfl).1
    obtain ⟨r, hr, v, g, h⟩ := (no q hq).2
    exact bad r (hr.trans hq) z (T.mono hr ((T.tree e f).2 xz)) ((T.tree g h).2 yz)

end SystemName

end Posets

/-! ### Boolean valued trees

We come to names for trees in terms of Boolean values. We look at such a tree only below some
element p of the algebra: all values are at most p, and p forces the axioms of a tree.
-/

namespace Posets
variable {μ d : Cardinal.{u}} {P B : Type u} [Preorder P] [CompleteBooleanAlgebra B] {p : B}

/-- A Boolean valued tree of height d whose levels are indexed by μ, below the element p of B. Here
`present x` is the Boolean value of the statement that the node x belongs to the tree, and
`edge x y` that of the statement that x lies below y. -/
structure BooleanTree (B : Type u) [CompleteBooleanAlgebra B] (μ d : Cardinal.{u}) (p : B) where
  present : SystemNode μ d → B
  edge : SystemNode μ d → SystemNode μ d → B
  /-- It is forced by p that every level has a node, and all values are at most p. -/
  level : ∀ i, (⨆ v, present (i, v)) = p
  /-- A node which lies below another one belongs to the tree. -/
  source : ∀ x y, edge x y ≤ present x
  /-- On every lower level a node has a predecessor. -/
  pred : ∀ i y, i < y.1 → present y ≤ ⨆ v, edge (i, v) y
  trans : ∀ x y z, edge x y ⊓ edge y z ≤ edge x z
  /-- Two nodes on different levels below a common node are comparable. -/
  compare : ∀ x y z, x.1 < y.1 → edge x z ⊓ edge y z ≤ edge x y
  /-- Two nodes on one level below a common node are equal. -/
  unique : ∀ x y z, x.1 = y.1 → x ≠ y → edge x z ⊓ edge y z = ⊥

namespace BooleanTree
variable (S : BooleanTree B μ d p)

/-- The Boolean values of the ordering are at most p. -/
theorem edge_le (x y : SystemNode μ d) : S.edge x y ≤ p :=
  (S.source x y).trans ((le_iSup (fun v ↦ S.present (x.1, v)) x.2).trans_eq (S.level x.1))

/-- Let P be dense in B. The incompatible pairs of nodes of a Boolean valued tree: a condition
forces that x and y are incompatible if it forces that no node lies above both of them. -/
def incompatibleNodes (b : CompletionMap P B) : IncompatibleNodes P d (Idx μ) where
  bad q x y := b q ≤ (⨆ z, S.edge x z ⊓ S.edge y z)ᶜ
  keep l h := (b.monotone l).trans h
  distinct q i x y n := by
    rw [iSup_eq_bot.mpr fun z ↦ S.unique (i, x) (i, y) z rfl fun e ↦ n (congrArg Prod.snd e),
      compl_bot]
    exact le_top
  split {q x y z} xz yz h := by
    -- If some node lies above x and z, and some node above y and z, then x and y are below z.
    have l : b q ≤ ⨆ i : Bool, bif i then (⨆ w, S.edge x w ⊓ S.edge z w)ᶜ else
        (⨆ w, S.edge y w ⊓ S.edge z w)ᶜ := by
      rw [iSup_bool_eq, Bool.cond_true, Bool.cond_false, ← compl_inf]
      exact h.trans (compl_le_compl ((inf_le_inf (iSup_le fun w ↦ S.compare x z w xz)
        (iSup_le fun w ↦ S.compare y z w yz)).trans (le_iSup (fun w ↦ S.edge x w ⊓ S.edge y w) z)))
    obtain ⟨r, hr, i | i, k⟩ := exists_le_component b _ l
    · exact ⟨r, hr, .inr k⟩
    · exact ⟨r, hr, .inl k⟩

end BooleanTree

end Posets

end TreeProperty
