module

public import Mathlib.Order.BooleanSubalgebra
public import NoAronszajn.BooleanModels.NoNewSubsets

/-!
# Inverse limits of complete Boolean algebras

In the terminal forcing we shall have to put together a long sequence of complete Boolean algebras B
i, each of which has settled the tree property below some cardinal. In what sense is there a limit?
The usual iterations of forcing have homomorphisms from the earlier algebras to the later ones, and
one takes a direct or an inverse limit of partial orderings. Here the situation is different. We
have projections in the other direction, homomorphisms from B j to B i for i ≤ j, which preserve
finite operations and joins of fewer than κ elements, but in general not all joins.

**The idea.** The inverse limit consists of the threads: a thread is a choice of x i in B i, for all
i, such that x j is mapped to x i for i ≤ j. The index set has fewer than κ elements. Finite
operations and joins of fewer than κ threads may be computed in each coordinate, since the
homomorphisms preserve them. For an arbitrary join this is false, because the coordinatewise join
need not be a thread. But it is increasing in a suitable sense, and there is a least thread above
it: at i we take the join of the images of what we have at all later j. So the threads form a
complete Boolean algebra.

Can every element of B i be extended to a thread? For this we need a condition. We call a system
over a well-ordered index set continuous if every coherent choice of coordinates at the indices
below j is given by an element of B j, and if this element is unique in case j is a limit. If j is
the successor of i, the condition says that the homomorphism from B j to B i is surjective. If j is
a limit, it says that B j is the inverse limit of the earlier algebras. In a continuous system every
element of B i is the value at i of a thread. We prove this for a whole matrix with disjoint
rows, provided such matrices can be lifted through individual successor maps.

## Main definitions

* `InverseLimits.PreservesSmallJoins`: a homomorphism preserves joins of fewer than κ elements.
* `InverseLimits.InverseSystem`: an inverse system. `InverseLimits.InverseLimit`: the set of its
  threads, which `InverseLimits.algebra` makes a complete Boolean algebra.
* `InverseLimits.threadJoin`: the join of a set of threads.
* `InverseLimits.evalAt`: the evaluation of threads at an index.
* `InverseLimits.Continuous`: continuity of a system over a linearly ordered index set.

## Main results

* `InverseLimits.coordinate`, `InverseLimits.coordinate_meet`: joins and meets of fewer than κ
  threads are computed at each index.
* `InverseLimits.eval_iSup`: the values of an arbitrary join of threads, in terms of cofinally many
  indices.
* `InverseLimits.Continuous.liftRows`: one-step lifts of disjoint rows give lifts to the limit.
* `InverseLimits.evalAt_surjective`: for a continuous system the evaluation of threads at an index
  is surjective.
* `InverseLimits.evalAt_preservesSmallJoins`: this evaluation preserves joins of fewer than κ
  elements.
-/

@[expose] public section

open Cardinal Set Order
open scoped Classical
universe u v
noncomputable section

namespace TreeProperty.InverseLimits

/-! ### Homomorphisms which preserve small joins

A homomorphism which preserves joins of fewer than κ elements also preserves meets of fewer than κ
elements, and its restrictions have the same property.
-/

section
open BV
open scoped BV.ConeAlgebra
variable {κ : Cardinal.{u}} {B C X : Type u} [CompleteBooleanAlgebra B] [CompleteBooleanAlgebra C]
    {F : BoundedLatticeHom B C}

/-- F preserves joins of fewer than κ elements. -/
def PreservesSmallJoins (κ : Cardinal.{u}) (F : BoundedLatticeHom B C) :=
  ∀ X : Type u, #X < κ → ∀ f : X → B, F (⨆ i, f i) = ⨆ i, F (f i)

/-- A homomorphism which preserves joins of fewer than κ elements preserves meets of fewer than κ
elements. -/
theorem PreservesSmallJoins.meet (h : PreservesSmallJoins κ F) (k : #X < κ) (g : X → B) :
    F (⨅ x, g x) = ⨅ x, F (g x) := by
  apply compl_injective
  rw [← map_compl', compl_iInf, compl_iInf, h X k]
  exact iSup_congr fun x ↦ map_compl' F _

/-- The homomorphism F followed by the restriction to C↾c. -/
def ontoCone (F : BoundedLatticeHom B C) (c : C) : BoundedLatticeHom B (↥(Iic c)) where
  toFun t := ConeAlgebra.restrict c (F t)
  map_sup' x y := by rw [map_sup, map_sup]
  map_inf' x y := by rw [map_inf, map_inf]
  map_bot' := by rw [map_bot, map_bot]
  map_top' := by rw [map_top, map_top]

/-- If F preserves joins of fewer than κ elements, then so does its restriction to C↾c. -/
theorem PreservesSmallJoins.cone (h : PreservesSmallJoins κ F) (c : C) :
    PreservesSmallJoins κ (ontoCone F c) := by
  intro X k g
  change ConeAlgebra.restrict _ (F _) = _
  rw [h _ k, map_iSup]
  rfl

end

/-! ### Inverse systems and threads

The homomorphisms go from later to earlier algebras. We do not require that they preserve arbitrary
joins. The threads form a subalgebra of the product of all B i, so finite operations are computed at
each index.
-/

section

/-- An inverse system of complete Boolean algebras B i over a partially ordered index set I of size
less than κ, in which any two indices have a supremum, with homomorphisms from later to earlier
algebras which preserve joins of fewer than κ elements. Note that they need not preserve arbitrary
joins. -/
structure InverseSystem (κ : Cardinal.{u}) {I : Type u} [SemilatticeSup I] (B : I → Type u)
    [∀ i, CompleteBooleanAlgebra (B i)] where
  short : #I < κ
  /-- The homomorphism from the later algebra B j to the earlier algebra B i. -/
  back : ∀ {i j : I}, i ≤ j → BoundedLatticeHom (B j) (B i)
  /-- For i = j it is the identity. -/
  same : ∀ (i : I) (x : B i), back (le_refl i) x = x
  /-- The composition of two of the homomorphisms is one of them. -/
  across : ∀ {i j k : I} (e : i ≤ j) (f : j ≤ k) (x : B k), back e (back f x) = back (e.trans f) x
  small : ∀ {i j : I} (e : i ≤ j), PreservesSmallJoins κ (back e)

variable {κ : Cardinal.{u}} {I : Type u} [SemilatticeSup I] {B : I → Type u}
    [∀ i, CompleteBooleanAlgebra (B i)] (R : InverseSystem κ B)

/-- The algebra of threads. A family x with values in the algebras B i is a thread if for i ≤ j its
value at j is mapped to its value at i. -/
def threads : BooleanSubalgebra (∀ i, B i) where
  carrier := {x | ∀ ⦃i j⦄ (h : i ≤ j), R.back h (x j) = x i}
  supClosed' _ hx _ hy _ _ e := (map_sup _ _ _).trans (congrArg₂ _ (hx e) (hy e))
  infClosed' _ hx _ hy _ _ e := (map_inf _ _ _).trans (congrArg₂ _ (hx e) (hy e))
  compl_mem' hx _ _ e := (map_compl' _ _).trans (congrArg _ (hx e))
  bot_mem' _ _ _ := map_bot _

/-- The inverse limit: the set of all threads. -/
def InverseLimit := ↥(threads R)

end

/-! ### Joins and meets of threads

The coordinatewise join of a set S of threads need not be a thread, but its value at i is at most
the image of its value at any later index j. So at i we take the join of the images of all these
values. This is a thread, since the index set is directed and has fewer than κ elements, and it is
the least one above all members of S. The meet of S is the join of all threads which lie below the
members of S.
-/

section
variable {κ : Cardinal.{u}} {I : Type u} [SemilatticeSup I] {B : I → Type u}
    [∀ i, CompleteBooleanAlgebra (B i)] (R : InverseSystem κ B)

/-- The join of a set S of threads. Its value at i is the join, over all j ≥ i, of the images of the
joins which are formed at the index j. -/
def threadJoin (S : Set (threads R)) : threads R := by
  refine ⟨fun i ↦ ⨆ j : Ici i, R.back j.2 (⨆ x : S, x.val.val j), fun i j e ↦ ?_⟩
  change R.back e (⨆ k : Ici j, _) = _
  rw [R.small e _ ((mk_subtype_le _).trans_lt R.short)]
  refine le_antisymm (iSup_le fun k ↦ ?_) (iSup_le fun k ↦ ?_)
  · rw [R.across]
    exact le_iSup_of_le (⟨k, e.trans k.2⟩ : Ici i) le_rfl
  -- If the index k is not above j, we pass to a common later index.
  refine le_iSup_of_le (⟨j ⊔ k, le_sup_left⟩ : Ici j) ?_
  rw [R.across, ← R.across k.2 le_sup_right]
  refine OrderHomClass.mono _ (iSup_le fun x ↦ ?_)
  rw [← x.val.2 le_sup_right]
  exact OrderHomClass.mono _ (le_iSup (fun x : S ↦ x.val.val (j ⊔ k)) x)

/-- This is the least thread above all members of S. -/
theorem isLUB_threadJoin (S : Set (threads R)) : IsLUB S (threadJoin R S) := by
  refine ⟨fun x h i ↦ ?_, fun y h i ↦ iSup_le fun j ↦ ?_⟩
  · refine le_iSup_of_le (⟨i, le_rfl⟩ : Ici i) ((R.same i _).ge.trans (OrderHomClass.mono _ ?_))
    exact le_iSup (fun x : S ↦ x.val.val i) ⟨x, h⟩
  exact (OrderHomClass.mono _ (iSup_le fun x ↦ h x.2 j)).trans_eq (y.2 j.2)

/-- The threads of an inverse system form a complete Boolean algebra. -/
instance algebra : CompleteBooleanAlgebra (InverseLimit R) where
  __ := BooleanSubalgebra.instBooleanAlgebraCoe (threads R)
  sSup := threadJoin R
  sInf S := threadJoin R (lowerBounds (α := threads R) S)
  isLUB_sSup := isLUB_threadJoin R
  isGLB_sInf _ := (isLUB_lowerBounds (α := threads R)).mp (isLUB_threadJoin R _)

/-- The evaluation of threads at the index i, a homomorphism from the limit to B i. -/
def evalAt (i : I) : BoundedLatticeHom (InverseLimit R) (B i) where
  toFun x := x.val i
  map_sup' _ _ := rfl
  map_inf' _ _ := rfl
  map_bot' := rfl
  map_top' := rfl

/-! ### Coordinates of joins and meets

For fewer than κ threads the coordinatewise join is a thread, since the homomorphisms preserve it.
So it is the join in the limit.
-/

/-- Joins of fewer than κ threads are computed at each index. -/
theorem coordinate {X : Type u} (h : #X < κ) (f : X → InverseLimit R) (i) :
    (⨆ x, f x).val i = ⨆ x, (f x).val i := by
  let z : InverseLimit R := ⟨fun i ↦ ⨆ x, (f x).val i, fun i j e ↦
    (R.small e X h _).trans (iSup_congr fun x ↦ (f x).2 e)⟩
  have a : (⨆ x, f x) ≤ z := iSup_le fun x j ↦ le_iSup (fun w ↦ (f w).val j) x
  exact le_antisymm (a i) (iSup_le fun x ↦ (le_iSup f x : f x ≤ _) i)

/-- The evaluation at an index preserves joins of fewer than κ elements. -/
theorem evalAt_preservesSmallJoins (i : I) : PreservesSmallJoins κ (evalAt R i) :=
  fun _ h g ↦ coordinate R h g i

/-- Meets of fewer than κ threads are computed at each index. -/
theorem coordinate_meet {X : Type u} (h : #X < κ) (f : X → InverseLimit R) (i) :
    (⨅ x, f x).val i = ⨅ x, (f x).val i :=
  (evalAt_preservesSmallJoins R i).meet h f

/-- A nonzero thread has a nonzero value at some index. -/
theorem exists_coordinate_ne_bot {p : InverseLimit R} (n : p ≠ ⊥) : ∃ i, p.val i ≠ ⊥ := by
  by_contra! e
  exact n (Subtype.ext (funext e))

/-- If the value of a thread at i is not 0, then its value at every j ≥ i is not 0. -/
theorem later {i j : I} {p : InverseLimit R} (n : p.val i ≠ ⊥) (e : i ≤ j) : p.val j ≠ ⊥ :=
  fun g ↦ n (by rw [← p.property e, g, map_bot])

end

/-! ### Threads are determined by cofinally many values

Whether a thread is 0 can be seen at cofinally many indices. The value at i of the join of a family
of threads can be computed as follows. We form the joins of the values at later indices, for a
cofinal set of them; we take the images of these joins at i, and we form the join of the images.
-/

section
variable {I S : Type u} [SemilatticeSup I] {κ : Cardinal.{u}} {D : I → Type u}
    [∀ i, CompleteBooleanAlgebra (D i)] (R : InverseSystem κ D) (r : S → I)
    (cofinal : ∀ i, ∃ s, i ≤ r s)

include cofinal

/-- Let cofinally many indices be given. A nonzero thread has a nonzero value at one of them. -/
theorem seen_at {x : InverseLimit R} (n : x ≠ ⊥) : ∃ s, x.val (r s) ≠ ⊥ :=
  let ⟨i, h⟩ := exists_coordinate_ne_bot R n
  (cofinal i).imp fun _ ↦ later R h

/-- The value at i of the join of a family of threads: for cofinally many later indices we form the
join of the values there, we take its image at i, and we form the join of all these images. -/
theorem eval_iSup {X : Sort*} (f : X → InverseLimit R) (i : I) :
    (⨆ x, f x).val i = ⨆ s, ⨆ e : i ≤ r s, R.back e (⨆ x, (f x).val (r s)) := by
  -- For one inequality we replace the later index j by an index r s above it.
  apply le_antisymm
  · change (⨆ j : Ici i, R.back j.2 (⨆ x : range f, x.val.val j)) ≤ _
    refine iSup_le fun j ↦ ?_
    obtain ⟨s, e⟩ := cofinal j.val
    refine le_iSup_of_le s (le_iSup_of_le (j.property.trans e) ?_)
    rw [← R.across j.property e]
    refine OrderHomClass.mono _ (iSup_le ?_)
    rintro ⟨_, x, rfl⟩
    change (f x).val j.val ≤ _
    rw [← (f x).property e]
    exact OrderHomClass.mono _ (le_iSup (fun t ↦ (f t).val (r s)) x)
  -- The other inequality is clear for each s.
  refine iSup_le fun s ↦ iSup_le fun e ↦ ?_
  rw [← (⨆ x, f x).property e]
  exact OrderHomClass.mono _ (iSup_le fun x ↦ le_iSup f x (r s))

end

/-! ### Systems along a linear ordering

If the index set is linearly ordered, then it suffices to give the homomorphisms from B j to B i for
i < j. For i = j we take the identity.
-/

section
variable {κ : Cardinal.{u}} {I : Type u} [LinearOrder I] {B : I → Type u}
    [∀ i, CompleteBooleanAlgebra (B i)] (n : #I < κ)
    (F : ∀ i j, i < j → BoundedLatticeHom (B j) (B i))
    (across : ∀ i j k (e : i < j) (f : j < k) x, F i j e (F j k f x) = F i k (e.trans f) x)
    (small : ∀ i j e, PreservesSmallJoins κ (F i j e))

/-- The inverse system which is given by homomorphisms F i j for i < j. -/
def InverseSystem.ofLT : InverseSystem κ B where
  short := n
  back {i j} e := if h : i < j then F i j h else (le_antisymm e (le_of_not_gt h)) ▸ .id (B i)
  same i x := by rw [dite_eq_right (lt_irrefl i)]; rfl
  across {i j k} e f x := by
    rcases e.eq_or_lt with rfl | e
    · rw [dite_eq_right (lt_irrefl i)]; rfl
    rcases f.eq_or_lt with rfl | f
    · rw [dite_eq_right (lt_irrefl j)]; rfl
    rw [dite_eq_left e, dite_eq_left f, dite_eq_left (e.trans f), across]
  small {i j} e X l f := by
    rcases e.eq_or_lt with rfl | e
    · rw [dite_eq_right (lt_irrefl i)]; rfl
    · rw [dite_eq_left e, small i j e X l]

/-- For i < j the homomorphism of this system is the given one. -/
theorem InverseSystem.ofLT_back {i j : I} (h : i < j) :
    (InverseSystem.ofLT n F across small).back h.le = F i j h := dite_eq_left h

end

/-! ### Continuous systems

From now on the index set is linearly ordered. Intuitively, continuity says that everything new
happens at the successors: at a limit index j the algebra B j is the inverse limit of the earlier
ones.
-/

section
variable {κ : Cardinal.{u}} {I : Type u} [LinearOrder I] {B : I → Type u}
    [∀ i, CompleteBooleanAlgebra (B i)] (R : InverseSystem κ B)

/-- Say that the system is continuous if and only if the index set is well-ordered and, for every
index j, every coherent family of elements x i at the indices i < j is given by an element of B j,
which is unique if j is a limit. If j is the successor of i, this means that the homomorphism from
B j to B i is surjective. -/
structure Continuous : Prop where
  wellFounded : WellFoundedLT I
  realizes : ∀ j (x : ∀ i : Iio j, B i),
    (∀ (i k : Iio j) (e : i.val ≤ k.val), R.back e (x k) = x i) →
      ∃ b, ∀ i : Iio j, R.back (le_of_lt i.2) b = x i
  determined : ∀ j, IsSuccLimit j → ∀ b c : B j,
    (∀ i : Iio j, R.back (le_of_lt i.2) b = R.back (le_of_lt i.2) c) → b = c

/-! ### Lifting disjoint rows

An enumeration is a matrix with disjoint rows. To lift it to the limit, it suffices to lift
such matrices at individual successor steps. At a limit, disjointness is tested coordinatewise.
There is no bound on the number of columns.
-/
variable {R} {t : I}

/-- Lift a name for a partial function. At a successor the proposed rows may overlap.
It suffices to make them disjoint without changing their image at the preceding stage. -/
theorem Continuous.liftRows (c : Continuous R) {X Y : Type u} {a : X → Y → B t}
    (ha : IsSingleValued a)
    (step : ∀ i j (s : i ⋖ j), t ≤ i → ∀ f : X → Y → B i, IsSingleValued f →
      ∀ b : X → Y → B j, (∀ x y, R.back s.le (b x y) = f x y) →
        ∃ g : X → Y → B j, IsSingleValued g ∧ ∀ x y, R.back s.le (g x y) = f x y) :
    ∃ g : X → Y → InverseLimit R, IsSingleValued g ∧ ∀ x y, (g x y).val t = a x y := by
  have _ := c.wellFounded
  obtain ⟨g, hg⟩ := exists_recursion (fun j (f : ∀ i : Iio j, X → Y → B i) (b : X → Y → B j) ↦
      (∀ i x y, R.back (le_of_lt i.2) (b x y) = f i x y) ∧ IsSingleValued b ∧
        ∀ e : j ≤ t, ∀ x y, b x y = R.back e (a x y)) <| by
    intro j f ih
    by_cases e : j ≤ t
    · -- Earlier rows are dictated by the row at t.
      refine ⟨fun x y ↦ R.back e (a x y), fun i x y ↦ ?_, fun x y z h ↦ ?_, fun _ _ _ ↦ rfl⟩
      · exact (R.across _ _ _).trans ((ih i).2.2 _ x y).symm
      rw [← map_inf, ha x y z h, map_bot]
    have tj := lt_of_not_ge e
    -- First realize the entries. At a limit this already gives disjoint rows.
    choose b hb using fun x y ↦ c.realizes j (fun i ↦ f i x y) fun i k h ↦ by
      rcases h.eq_or_lt with h | h
      · obtain rfl := Subtype.ext h
        exact R.same _ _
      exact (ih k).1 ⟨i, h⟩ x y
    by_cases l : IsSuccLimit j
    · refine ⟨b, fun i x y ↦ hb x y i, fun x y z h ↦ c.determined j l _ _ fun i ↦ ?_,
        fun u ↦ (e u).elim⟩
      rw [map_inf, hb x y i, hb x z i, (ih i).2.1 x y z h, map_bot]
    obtain ⟨i, s⟩ := not_isSuccPrelimit_iff.mp fun p ↦ l ⟨fun m ↦ m.not_lt tj, p⟩
    obtain ⟨g, hg, h⟩ := step i j s (s.le_of_lt tj) _ (ih ⟨i, s.lt⟩).2.1 b
      (fun x y ↦ hb x y ⟨i, s.lt⟩)
    refine ⟨g, fun k x y ↦ ?_, hg, fun u ↦ (e u).elim⟩
    rw [← R.across (s.le_of_lt k.2) s.le, h, ← hb x y ⟨i, s.lt⟩, R.across, hb]
  refine ⟨fun x y ↦ ⟨fun i ↦ g i x y, fun i j e ↦ ?_⟩,
    fun x y z h ↦ Subtype.ext (funext fun i ↦ (hg i).2.1 x y z h),
    fun x y ↦ ((hg t).2.2 le_rfl x y).trans (R.same _ _)⟩
  rcases e.eq_or_lt with rfl | e
  · exact R.same _ _
  exact (hg j).1 ⟨i, e⟩ x y

variable (R) in
/-- A single element is the case of a one by one matrix. -/
theorem evalAt_surjective (c : Continuous R) (t) : Function.Surjective (evalAt R t) := by
  intro b
  have one {i} (x : PUnit.{u+1} → PUnit.{u+1} → B i) : IsSingleValued x :=
    fun _ _ _ h ↦ (h (Subsingleton.elim _ _)).elim
  obtain ⟨g, _, k⟩ := c.liftRows (one fun _ _ ↦ b) fun _ _ _ _ _ _ a h ↦ ⟨a, one a, h⟩
  exact ⟨_, k ⟨⟩ ⟨⟩⟩

/-- The indices of a continuous system are well-ordered. So if there is no last index, then every
index has an immediate successor. -/
theorem Continuous.exists_covBy [NoMaxOrder I] (c : Continuous R) (i : I) : ∃ j, i ⋖ j :=
  have _ := c.wellFounded
  exists_covBy_of_wellFoundedLT (not_isMax i)

end

end TreeProperty.InverseLimits
