module

public import Mathlib.ModelTheory.ElementaryMaps
public import Mathlib.SetTheory.Cardinal.Regular
public import Mathlib.SetTheory.ZFC.Ordinal

/-!
# No Aronszajn trees above ω₁, from a Vopěnka cardinal

This file states two theorems, and defines every notion which they use. The main one is
`countableTransitiveModel`:

  If there is a Vopěnka cardinal, then there is a countable transitive model of ZFC in which no
  regular cardinal above ω₁ carries an Aronszajn tree.

In other words, in this model every regular cardinal greater than ω₁ has the tree property. The
other one, `noAronszajnTrees`, is the same assertion for some model `(M,E)`, where nothing is said
about well-foundedness. It follows from the first.

The file imports only Mathlib. It takes from it cardinals, inaccessible cardinals, first-order
languages and structures, elementary embeddings, and the type `ZFSet` of sets with its membership
relation.

A model of ZFC is a set `M` with a binary relation `E` which satisfies all axioms of ZFC; `E x y` is
read "`x ∈ y`". Everything about `(M,E)` is said from inside the model. Ordinals, cardinals,
functions and trees are elements of `M`, and "ω₁", "regular cardinal" and "Aronszajn tree" have the
meaning which they have in `(M,E)`.

What is not claimed: the model is not said to be a forcing extension of another model. In
`noAronszajnTrees` it may moreover be ill-founded, that is, `E` need not be well-founded from
outside. The theorems are implications in Lean, and not statements about the consistency of
theories. The README explains what follows about consistency.
-/

@[expose] public section

set_option autoImplicit false
open Cardinal FirstOrder
universe u

namespace NoAronszajn

/-! ### The hypothesis -/

/-- `T` is a Vopěnka cardinal: `T` is inaccessible, and among any `T` many structures, each of size
less than `T`, for one language of size less than `T`, there are two with an elementary embedding of
the first in the second. -/
def IsVopenka (T : Cardinal.{u}) : Prop :=
  T.IsInaccessible ∧
  ∀ (L : Language.{u, u}) (I : Type u) (S : I → Type u) [∀ i, L.Structure (S i)],
    L.card < T → #I = T → (∀ i, #(S i) < T) → ∃ i j, i ≠ j ∧ Nonempty (S i ↪ₑ[L] S j)

/-! ### Models of ZFC -/

/-- Formulas of the language of set theory in the variables `x₀, …, xₙ₋₁`. -/
inductive Formula : ℕ → Type
  /-- `xᵢ ∈ xⱼ` -/
  | mem {n : ℕ} (i j : Fin n) : Formula n
  /-- `xᵢ = xⱼ` -/
  | eq {n : ℕ} (i j : Fin n) : Formula n
  | not {n : ℕ} (φ : Formula n) : Formula n
  | and {n : ℕ} (φ ψ : Formula n) : Formula n
  /-- `∃ xₙ, φ` -/
  | ex {n : ℕ} (φ : Formula (n + 1)) : Formula n

section

variable {M : Type*} (E : M → M → Prop)

/-- The formula `φ` holds in `(M,E)` when `xᵢ` has the value `v i`. -/
def Formula.Holds : {n : ℕ} → Formula n → (Fin n → M) → Prop
  | _, .mem i j, v => E (v i) (v j)
  | _, .eq i j, v => v i = v j
  | _, .not φ, v => ¬ φ.Holds v
  | _, .and φ ψ, v => φ.Holds v ∧ ψ.Holds v
  | _, .ex φ, v => ∃ x, φ.Holds (Fin.snoc (α := fun _ ↦ M) v x)

/-- `(M,E)` is a model of ZFC. -/
structure ZFC : Prop where
  extensionality : ∀ x y, (∀ z, E z x ↔ E z y) → x = y
  foundation : ∀ x, (∃ y, E y x) → ∃ y, E y x ∧ ∀ z, E z y → ¬ E z x
  /-- `{x,y}` exists. -/
  pairing : ∀ x y, ∃ z, ∀ u, E u z ↔ u = x ∨ u = y
  /-- `⋃ x` exists. -/
  union : ∀ x, ∃ z, ∀ u, E u z ↔ ∃ y, E y x ∧ E u y
  /-- The power set of `x` exists. -/
  powerset : ∀ x, ∃ z, ∀ u, E u z ↔ ∀ w, E w u → E w x
  /-- Some set contains `∅` and is closed under `y ↦ y ∪ {y}`. -/
  infinity : ∃ x, (∃ e, E e x ∧ ∀ z, ¬ E z e) ∧
    ∀ y, E y x → ∃ s, E s x ∧ ∀ z, E z s ↔ E z y ∨ z = y
  /-- `{u ∈ x : φ(p,u)}` exists, for every formula `φ` and all parameters `p`. -/
  separation : ∀ (n : ℕ) (φ : Formula (n + 1)) (p : Fin n → M) (x : M),
    ∃ z, ∀ u, E u z ↔ E u x ∧ φ.Holds E (Fin.snoc (α := fun _ ↦ M) p u)
  /-- If `φ(p,u,v)` defines a function `u ↦ v` on `x`, then the set of its values exists. -/
  replacement : ∀ (n : ℕ) (φ : Formula (n + 2)) (p : Fin n → M) (x : M),
    (∀ u, E u x → ∃! v,
      φ.Holds E (Fin.snoc (α := fun _ ↦ M) (Fin.snoc (α := fun _ ↦ M) p u) v)) →
    ∃ z, ∀ v, E v z ↔ ∃ u, E u x ∧
      φ.Holds E (Fin.snoc (α := fun _ ↦ M) (Fin.snoc (α := fun _ ↦ M) p u) v)
  /-- Every set `x` of non-empty, pairwise disjoint sets has a set `c` which meets each of them in
  exactly one point. -/
  choice : ∀ x, (∀ y, E y x → ∃ u, E u y) →
    (∀ y z, E y x → E z x → (∃ u, E u y ∧ E u z) → y = z) →
    ∃ c, ∀ y, E y x → ∃! u, E u c ∧ E u y

/-! ### Functions, ordinals and cardinals -/

/-- `p` is the ordered pair `(a,b) = {{a},{a,b}}`. -/
def IsPair (p a b : M) : Prop :=
  ∀ u, E u p ↔ (∀ z, E z u ↔ z = a) ∨ (∀ z, E z u ↔ z = a ∨ z = b)

/-- `(a,b) ∈ r`. -/
def Rel (r a b : M) : Prop := ∃ p, IsPair E p a b ∧ E p r

/-- `f` is a function from `a` to `b`: a subset of `a × b` with exactly one value for every
`x ∈ a`. -/
def IsFunction (f a b : M) : Prop :=
  (∀ p, E p f → ∃ x y, E x a ∧ E y b ∧ IsPair E p x y) ∧ ∀ x, E x a → ∃! y, Rel E f x y

/-- `|a| ≤ |b|`: there is an injective function from `a` to `b`. -/
def Injects (a b : M) : Prop :=
  ∃ f, IsFunction E f a b ∧ ∀ x y z, Rel E f x z → Rel E f y z → x = y

/-- `f` is a bijection from `a` to `b`. -/
def IsBijection (f a b : M) : Prop :=
  IsFunction E f a b ∧ ∀ y, E y b → ∃! x, Rel E f x y

/-- `a` is a transitive set. -/
def IsTransitive (a : M) : Prop := ∀ x, E x a → ∀ y, E y x → E y a

/-- `a` is an ordinal: a transitive set of transitive sets. -/
def IsOrdinal (a : M) : Prop := IsTransitive E a ∧ ∀ x, E x a → IsTransitive E x

/-- `a` is a limit ordinal, not zero. -/
def IsLimit (a : M) : Prop :=
  IsOrdinal E a ∧ (∃ x, E x a) ∧ ∀ x, E x a → ∃ y, E y a ∧ E x y

/-- `w = ω`, the least limit ordinal. -/
def IsOmega (w : M) : Prop := IsLimit E w ∧ ∀ x, E x w → ¬ IsLimit E x

/-- `a = ω₁`, the least uncountable ordinal. -/
def IsOmega1 (a : M) : Prop :=
  IsOrdinal E a ∧ ∃ w, IsOmega E w ∧ ¬ Injects E a w ∧ ∀ x, E x a → Injects E x w

/-- `k` is a cardinal: an ordinal with no injective function into a smaller ordinal. -/
def IsCardinal (k : M) : Prop := IsOrdinal E k ∧ ∀ a, E a k → ¬ Injects E k a

/-- `k` is an infinite regular cardinal: every function from a smaller ordinal to `k` is bounded
in `k`. -/
def IsRegular (k : M) : Prop :=
  IsCardinal E k ∧ IsLimit E k ∧
  ∀ a f, E a k → IsFunction E f a k → ∃ b, E b k ∧ ∀ x y, Rel E f x y → E y b

/-! ### Trees -/

/-- `(T,R)` is a tree: `R` is a strict partial order on the set `T`, and the predecessors of every
node are well-ordered by `R`. -/
structure IsTree (T R : M) : Prop where
  irreflexive : ∀ x, E x T → ¬ Rel E R x x
  transitive : ∀ x y z, E x T → E y T → E z T → Rel E R x y → Rel E R y z → Rel E R x z
  /-- The predecessors of `t` are linearly ordered. -/
  linear : ∀ t x y, E t T → E x T → E y T → Rel E R x t → Rel E R y t →
    Rel E R x y ∨ x = y ∨ Rel E R y x
  /-- Every non-empty set `s` of predecessors of `t` has a least element. -/
  least : ∀ t s, E t T → (∃ x, E x s) → (∀ x, E x s → E x T ∧ Rel E R x t) →
    ∃ x, E x s ∧ ∀ y, E y s → ¬ Rel E R y x

/-- The node `t` has height `a`: the set `p` of its predecessors, ordered by `R`, is isomorphic to
the ordinal `a`. -/
def HasHeight (T R t a : M) : Prop :=
  IsOrdinal E a ∧ ∃ p f, (∀ x, E x p ↔ E x T ∧ Rel E R x t) ∧ IsBijection E f p a ∧
    ∀ x y b c, Rel E f x b → Rel E f y c → (Rel E R x y ↔ E b c)

/-- `(T,R)` is a `k`-tree: every node has height less than `k`, and for every `a < k` the level `l`
of all nodes of height `a` is non-empty and of size less than `k`. -/
def IsKTree (k T R : M) : Prop :=
  IsTree E T R ∧ (∀ t, E t T → ∃ a, E a k ∧ HasHeight E T R t a) ∧
  ∀ a, E a k → ∃ l, (∀ t, E t l ↔ E t T ∧ HasHeight E T R t a) ∧
    (∃ t, E t l) ∧ ∃ b, E b k ∧ Injects E l b

/-- `B` is a cofinal branch of the `k`-tree `(T,R)`: a linearly ordered set of nodes which meets
every level. -/
def IsCofinalBranch (k T R B : M) : Prop :=
  (∀ x, E x B → E x T) ∧ (∀ x y, E x B → E y B → Rel E R x y ∨ x = y ∨ Rel E R y x) ∧
  ∀ a, E a k → ∃ t, E t B ∧ HasHeight E T R t a

/-- `(T,R)` is a `k`-Aronszajn tree: a `k`-tree without a cofinal branch. -/
def IsAronszajn (k T R : M) : Prop := IsKTree E k T R ∧ ¬ ∃ B, IsCofinalBranch E k T R B

/-- In `(M,E)` no regular cardinal above ω₁ carries an Aronszajn tree. -/
def NoAronszajnTreesAboveOmega1 : Prop :=
  ∃ a, IsOmega1 E a ∧ ∀ k, E a k → IsRegular E k → ¬ ∃ T R, IsAronszajn E k T R

end

end NoAronszajn

/-- If there is a Vopěnka cardinal, then there is a model of ZFC in which no regular cardinal above
ω₁ carries an Aronszajn tree. The model is a set `M` with a binary relation `E`, possibly
ill-founded. -/
theorem noAronszajnTrees {T : Cardinal.{u}} (h : NoAronszajn.IsVopenka T) :
    ∃ (M : Type) (E : M → M → Prop),
      NoAronszajn.ZFC E ∧ NoAronszajn.NoAronszajnTreesAboveOmega1 E := by
  sorry

/-- If there is a Vopěnka cardinal, then there is a countable transitive set `A` such that `A`, with
the membership relation of sets, is a model of ZFC in which no regular cardinal above ω₁ carries an
Aronszajn tree. -/
theorem countableTransitiveModel {T : Cardinal.{u}} (h : NoAronszajn.IsVopenka T) :
    ∃ A : ZFSet.{0}, A.IsTransitive ∧ A.toSet.Countable ∧
      NoAronszajn.ZFC (fun x y : A ↦ x.val ∈ y.val) ∧
      NoAronszajn.NoAronszajnTreesAboveOmega1 (fun x y : A ↦ x.val ∈ y.val) := by
  sorry
