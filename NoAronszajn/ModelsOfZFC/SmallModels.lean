module

public import Mathlib.SetTheory.ZFC.Ordinal
public import Mathlib.Tactic.DeriveCountable
public import NoAronszajn.ModelsOfZFC.Formulas

/-!
# Countable models and their collapses

We shall choose witnesses before we choose an ultrafilter. Thus we need the countable set of
closed Skolem terms, independently of their interpretation. The criterion for elementarity below
applies twice, first to the image of these terms and then to the inverse of the Mostowski collapse.

* `elementary_of_witnesses` is the Tarski–Vaught test.
* `ZFC.elementary` transfers all the axioms, including both schemes, and the tree assertion.
* `ZFC.collapse` gives a transitive set with ordinary membership.
-/

@[expose] public section

universe v w

namespace NoAronszajn

/-! ### Skolem functions

A term consists of a formula with n + 1 variables and of n terms, to which the Skolem function of
the formula is applied. For n = 0 we obtain the constants.
-/

/-- The terms which are built up from Skolem functions, one for every formula. -/
inductive SkolemTerm : Type
  | mk {n : ℕ} (φ : Formula (n + 1)) (t : Fin n → SkolemTerm) : SkolemTerm

deriving instance Countable for Formula

instance : Countable SkolemTerm := by
  obtain ⟨e, he⟩ := Countable.exists_injective_nat (Σ n : ℕ, Formula (n + 1) × (Fin n → ℕ))
  let c : SkolemTerm → ℕ := SkolemTerm.rec fun {n} φ _ v ↦ e ⟨n, φ, v⟩
  refine Function.Injective.countable (f := c) ?_
  intro x
  induction x with
  | @mk n φ t ih =>
    intro y h
    cases y with | @mk m ψ s =>
      change e ⟨n, φ, fun i ↦ c (t i)⟩ = e ⟨m, ψ, fun i ↦ c (s i)⟩ at h
      obtain ⟨rfl, h⟩ := Sigma.mk.inj (he h)
      obtain ⟨rfl, heq⟩ := Prod.mk.inj (eq_of_heq h)
      rw [show t = s from funext fun i ↦ ih i (congrFun heq i)]

section
variable {N : Type*} {M : Type*} {D : N → N → Prop} {E : M → M → Prop}

/-- A map preserving and reflecting membership is elementary if it is injective and its range
contains witnesses for existential formulas with parameters from the range. -/
theorem elementary_of_witnesses (f : N → M) (inj : Function.Injective f)
    (mem : ∀ x y, D x y ↔ E (f x) (f y))
    (w : ∀ {n : ℕ} (φ : Formula (n + 1)) (v : Fin n → N),
      (∃ x, φ.Holds E (Fin.snoc (α := fun _ ↦ M) (fun i ↦ f (v i)) x)) →
      ∃ x, φ.Holds E (Fin.snoc (α := fun _ ↦ M) (fun i ↦ f (v i)) (f x))) :
    ∀ {n : ℕ} (φ : Formula n) (v : Fin n → N), φ.Holds D v ↔ φ.Holds E fun i ↦ f (v i) := by
  intro n φ v
  induction φ with
  | mem i j => exact mem _ _
  | eq i j => exact inj.eq_iff.symm
  | not φ ih => exact not_congr (ih v)
  | and φ ψ ih ih' => exact and_congr (ih v) (ih' v)
  | @ex n φ ih =>
    have e (x) : φ.Holds D (Fin.snoc (α := fun _ ↦ N) v x) ↔
        φ.Holds E (Fin.snoc (α := fun _ ↦ M) (fun i ↦ f (v i)) (f x)) :=
      (ih _).trans (iff_of_eq (congrArg _ (Fin.comp_snoc f v x)))
    exact (exists_congr e).trans ⟨fun ⟨x, h⟩ ↦ ⟨f x, h⟩, w φ v⟩

end

/-! ### From a large model to a small one

For the two schemata we have to say that a given formula φ, with some variables replaced, defines
the corresponding predicates in both structures.
-/

section
variable {M : Type v} {E : M → M → Prop} {N : Type w} {D : N → N → Prop} {n k : ℕ}

/-- Let φ be a formula, and let its last variable stand for b and the others for the members of the
sequence a. The predicates which φ defines in the two structures are given by one formula. -/
theorem holds₁ (φ : Formula (k + 1)) (a : Fin k → Fin n) (b : Fin n) : OneFormula D E n
    (fun v ↦ φ.Holds D (Fin.snoc (α := fun _ ↦ N) (fun i ↦ v (a i)) (v b)))
    fun v ↦ φ.Holds E (Fin.snoc (α := fun _ ↦ M) (fun i ↦ v (a i)) (v b)) := by
  have h : OneFormula D E (k + 1) (φ.Holds D) (φ.Holds E) := ⟨φ, fun _ ↦ .rfl, fun _ ↦ .rfl⟩
  convert h.comp (Fin.snoc (α := fun _ ↦ Fin n) a b) using 3 <;>
    exact (Fin.comp_snoc _ _ _).symm

/-- The same is true if the last two variables are treated in this way. -/
theorem holds₂ (φ : Formula (k + 2)) (a : Fin k → Fin n) (b c : Fin n) : OneFormula D E n
    (fun v ↦ φ.Holds D
      (Fin.snoc (α := fun _ ↦ N) (Fin.snoc (α := fun _ ↦ N) (fun i ↦ v (a i)) (v b)) (v c)))
    fun v ↦ φ.Holds E (Fin.snoc (α := fun _ ↦ M) (Fin.snoc (α := fun _ ↦ M) (fun i ↦ v (a i)) (v b))
      (v c)) := by
  convert holds₁ (D := D) (E := E) φ (Fin.snoc (α := fun _ ↦ Fin n) a b) c using 4 <;>
    exact (Fin.comp_snoc _ _ _).symm

end

open OneFormula in
/-- The axioms and the tree assertion pass to elementary substructures, including both schemes. -/
theorem ZFC.elementary {M N : Type*} {E : M → M → Prop} {D : N → N → Prop}
    (z : ZFC E) (h : NoAronszajnTreesAboveOmega1 E) (f : N → M)
    (el : ∀ {n : ℕ} (φ : Formula n) (v : Fin n → N),
      φ.Holds D v ↔ φ.Holds E fun i ↦ f (v i)) : ZFC D ∧ NoAronszajnTreesAboveOmega1 D := by
  have down {n : ℕ} {P : (Fin n → N) → Prop} {Q : (Fin n → M) → Prop} (h : OneFormula D E n P Q)
      (v : Fin n → N) (q : Q fun i ↦ f (v i)) : P v := by
    obtain ⟨φ, a, b⟩ := h
    exact (a v).mp ((el φ v).mpr ((b _).mpr q))
  have closed {P Q : Prop} (h : OneFormula D E 0 (fun _ ↦ P) fun _ ↦ Q) (q : Q) : P :=
    down h Fin.elim0 q
  constructor
  · exact {
      extensionality := closed (by one_formula) z.extensionality
      foundation := closed (by one_formula) z.foundation
      pairing := closed (by one_formula) z.pairing
      union := closed (by one_formula) z.union
      powerset := closed (by one_formula) z.powerset
      infinity := closed (by one_formula) z.infinity
      separation := fun n φ p x ↦ by
        have h : OneFormula D E (n + 1) (fun v ↦ ∃ y, ∀ u, D u y ↔ D u (v (Fin.last n)) ∧
            φ.Holds D (Fin.snoc (α := fun _ ↦ N) (fun i ↦ v i.castSucc) u))
            fun v ↦ ∃ y, ∀ u, E u y ↔ E u (v (Fin.last n)) ∧
              φ.Holds E (Fin.snoc (α := fun _ ↦ M) (fun i ↦ v i.castSucc) u) := by
          one_formula [holds₁ _ _ _]
        simpa using down h (Fin.snoc (α := fun _ ↦ N) p x) (by simpa using z.separation n φ _ (f x))
      replacement := fun n φ p x ↦ by
        have h : OneFormula D E (n + 1) (fun v ↦ (∀ u, D u (v (Fin.last n)) → ∃! w, φ.Holds D
              (Fin.snoc (α := fun _ ↦ N) (Fin.snoc (α := fun _ ↦ N) (fun i ↦ v i.castSucc) u) w)) →
            ∃ y, ∀ w, D w y ↔ ∃ u, D u (v (Fin.last n)) ∧ φ.Holds D
              (Fin.snoc (α := fun _ ↦ N) (Fin.snoc (α := fun _ ↦ N) (fun i ↦ v i.castSucc) u) w))
            fun v ↦ (∀ u, E u (v (Fin.last n)) → ∃! w, φ.Holds E
              (Fin.snoc (α := fun _ ↦ M) (Fin.snoc (α := fun _ ↦ M) (fun i ↦ v i.castSucc) u) w)) →
            ∃ y, ∀ w, E w y ↔ ∃ u, E u (v (Fin.last n)) ∧ φ.Holds E
              (Fin.snoc (α := fun _ ↦ M)
                (Fin.snoc (α := fun _ ↦ M) (fun i ↦ v i.castSucc) u) w) := by
          one_formula [holds₂ _ _ _ _]
        simpa using down h (Fin.snoc (α := fun _ ↦ N) p x)
          (by simpa using z.replacement n φ _ (f x))
      choice := closed (by one_formula) z.choice }
  · exact closed (by
      one_formula [isOrdinal _, injects _ _, rel _ _ _, isFunction _ _ _, isTree _ _,
        hasHeight _ _ _ _]) h

/-- The membership structure on a set, with its actual elements as domain. -/
abbrev InSet (A : ZFSet.{0}) (x y : A) : Prop := x.val ∈ y.val

/-- Mostowski collapse. The elements of the model are actual sets, and the transitive range
inherits both the axioms and the tree assertion. -/
theorem ZFC.collapse {M : Type} {E : M → M → Prop} [Countable M] (z : ZFC E)
    (h : NoAronszajnTreesAboveOmega1 E) (wf : WellFounded E) :
    ∃ A : ZFSet.{0}, A.IsTransitive ∧ A.toSet.Countable ∧ ZFC (InSet A) ∧
      NoAronszajnTreesAboveOmega1 (InSet A) := by
  let c : M → ZFSet.{0} := wf.fix fun x f ↦ ZFSet.range (fun y : {y // E y x} ↦ f y y.2)
  have mem (x : M) (b : ZFSet.{0}) : b ∈ c x ↔ ∃ y, E y x ∧ c y = b := by
    have e : c x = ZFSet.range (fun y : {y // E y x} ↦ c y) := WellFounded.fix_eq _ _ _
    rw [e, ZFSet.mem_range]
    exact ⟨fun ⟨y, k⟩ ↦ ⟨y, y.2, k⟩, fun ⟨y, k, l⟩ ↦ ⟨⟨y, k⟩, l⟩⟩
  have inj : Function.Injective c := by
    intro x
    induction x using wf.induction with
    | h x ih =>
      intro y eq
      refine z.extensionality x y fun a ↦ ⟨fun ha ↦ ?_, fun ha ↦ ?_⟩
      · have m := (mem x _).mpr ⟨a, ha, rfl⟩
        rw [eq] at m
        obtain ⟨b, hb, k⟩ := (mem y _).mp m
        exact (ih a ha k.symm).symm ▸ hb
      · have m := (mem y _).mpr ⟨a, ha, rfl⟩
        rw [← eq] at m
        obtain ⟨b, hb, k⟩ := (mem x _).mp m
        exact ih b hb k ▸ hb
  let A := ZFSet.range c
  have tr : A.IsTransitive := by
    intro b hb a ha
    obtain ⟨x, rfl⟩ := ZFSet.mem_range.mp hb
    obtain ⟨y, _, rfl⟩ := (mem x _).mp ha
    exact ZFSet.mem_range_self _
  let e : M ≃ A := Equiv.ofBijective (fun x ↦ ⟨c x, ZFSet.mem_range_self x⟩)
    ⟨fun _ _ eq ↦ inj (congrArg Subtype.val eq), fun b ↦ by
      obtain ⟨x, hx⟩ := ZFSet.mem_range.mp b.property
      exact ⟨x, Subtype.ext hx⟩⟩
  refine ⟨A, tr, e.surjective.countable, z.elementary h e.symm
    (elementary_of_witnesses e.symm e.symm.injective ?_ ?_)⟩
  · intro x y
    obtain ⟨a, rfl⟩ := e.surjective x
    obtain ⟨b, rfl⟩ := e.surjective y
    rw [e.symm_apply_apply, e.symm_apply_apply]
    exact (mem b (c a)).trans ⟨fun ⟨i, k, l⟩ ↦ inj l ▸ k, fun k ↦ ⟨_, k, rfl⟩⟩
  · rintro n φ v ⟨x, k⟩
    exact ⟨e x, by rwa [e.symm_apply_apply]⟩

end NoAronszajn
