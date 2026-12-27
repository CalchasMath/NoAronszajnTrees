module

public import NoAronszajn.Statement

/-!
# Formulas

1. `NoAronszajn.Formula` has the same expressive power as Mathlib's first-order formulas in the
   language with one binary relation symbol (`formula_of_mathlib`, `mathlib_of_formula`). So
   Separation and Replacement hold in every model of `NoAronszajn.ZFC` for all first-order formulas
   with parameters (`separation_mathlib`, `replacement_mathlib`).
2. The conclusion of the main theorem is expressed by one first-order sentence, the same for all
   `(M,E)` (`conclusion_first_order`). It uses no notion from outside the model, such as
   well-foundedness, natural numbers or cardinality.
-/

@[expose] public section

open FirstOrder
set_option linter.style.haveILetI false
set_option linter.unusedVariables false
set_option warn.classDefReducibility false
universe u

namespace NoAronszajnTests

open NoAronszajn

/-! ## 1. Comparison with Mathlib's first-order logic -/

inductive MemRel : ℕ → Type
  | mem : MemRel 2

/-- The language with one binary relation symbol, as a language of Mathlib. -/
def setLanguage : Language := ⟨fun _ ↦ Empty, MemRel⟩

/-- `(M,E)` as a structure of Mathlib. -/
def asStructure {M : Type u} (E : M → M → Prop) : setLanguage.Structure M where
  funMap := fun f ↦ Empty.elim f
  RelMap := fun r ↦ match r with
    | .mem => fun v ↦ E (v 0) (v 1)

/-- Every term is a variable. -/
theorem term_var {α : Type} (t : setLanguage.Term α) : ∃ i, t = .var i := by
  cases t with
  | var i => exact ⟨i, rfl⟩
  | func f _ => exact Empty.elim f

/-- Every formula of Mathlib with `n` free and `m` bound variables is expressed by a
`NoAronszajn.Formula`. -/
theorem formula_of_mathlib {n m : ℕ} (φ : setLanguage.BoundedFormula (Fin n) m) :
    ∃ ψ : Formula (n + m), ∀ (M : Type u) (E : M → M → Prop) (v : Fin n → M) (xs : Fin m → M),
      ψ.Holds E (Fin.append v xs) ↔
        @Language.BoundedFormula.Realize setLanguage M (asStructure E) _ _ φ v xs := by
  -- the place of a variable
  have place : ∀ {m : ℕ} (t : setLanguage.Term (Fin n ⊕ Fin m)), ∃ k : Fin (n + m),
      ∀ (M : Type u) (E : M → M → Prop) (v : Fin n → M) (xs : Fin m → M),
        Fin.append v xs k =
          @Language.Term.realize setLanguage M (asStructure E) _ (Sum.elim v xs) t := by
    intro m t
    obtain ⟨i, rfl⟩ := term_var t
    rcases i with i | i
    · exact ⟨Fin.castAdd m i, fun M E v xs ↦ by simp⟩
    · exact ⟨Fin.natAdd n i, fun M E v xs ↦ by simp⟩
  induction φ with
  | falsum =>
    refine ⟨.ex (.and (.eq (Fin.last _) (Fin.last _)) (.not (.eq (Fin.last _) (Fin.last _)))), ?_⟩
    intro M E v xs
    simp [Formula.Holds, Language.BoundedFormula.Realize]
  | equal t₁ t₂ =>
    obtain ⟨k₁, h₁⟩ := place t₁
    obtain ⟨k₂, h₂⟩ := place t₂
    refine ⟨.eq k₁ k₂, fun M E v xs ↦ ?_⟩
    simp only [Formula.Holds, Language.BoundedFormula.Realize, h₁ M E, h₂ M E]
  | rel R ts =>
    cases R
    obtain ⟨k₁, h₁⟩ := place (ts 0)
    obtain ⟨k₂, h₂⟩ := place (ts 1)
    refine ⟨.mem k₁ k₂, fun M E v xs ↦ ?_⟩
    simp only [Formula.Holds, Language.BoundedFormula.Realize, h₁ M E, h₂ M E]
    rfl
  | imp φ₁ φ₂ ih₁ ih₂ =>
    obtain ⟨ψ₁, h₁⟩ := ih₁
    obtain ⟨ψ₂, h₂⟩ := ih₂
    refine ⟨.not (.and ψ₁ (.not ψ₂)), fun M E v xs ↦ ?_⟩
    simp only [Formula.Holds, Language.BoundedFormula.Realize, h₁ M E, h₂ M E]
    tauto
  | @all l φ ih =>
    obtain ⟨ψ, h⟩ := ih
    refine ⟨.not (.ex (.not ψ)), fun M E v xs ↦ ?_⟩
    simp only [Formula.Holds, Language.BoundedFormula.Realize, not_exists, not_not]
    refine forall_congr' fun x ↦ ?_
    rw [← h M E]
    have : Fin.append v (Fin.snoc (α := fun _ ↦ M) xs x) =
        (Fin.snoc (α := fun _ ↦ M) (Fin.append v xs) x : Fin (n + l + 1) → M) := by
      funext k
      refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) k
      · rw [Fin.append_left]
        have : (Fin.castAdd (l + 1) i : Fin (n + (l + 1))) =
            (Fin.castAdd l i : Fin (n + l)).castSucc := rfl
        rw [this, Fin.snoc_castSucc, Fin.append_left]
      · rw [Fin.append_right]
        refine Fin.lastCases ?_ (fun i ↦ ?_) i
        · rw [Fin.snoc_last]
          exact (Fin.snoc_last (α := fun _ ↦ M) _ _).symm
        · rw [Fin.snoc_castSucc]
          have : (Fin.natAdd n i.castSucc : Fin (n + (l + 1))) =
              (Fin.natAdd n i : Fin (n + l)).castSucc := rfl
          rw [this, Fin.snoc_castSucc, Fin.append_right]
    rw [this]

/-- Conversely, every `NoAronszajn.Formula` is expressed by a first-order formula of Mathlib. -/
theorem mathlib_of_formula {n : ℕ} (φ : Formula n) :
    ∃ ψ : setLanguage.BoundedFormula Empty n, ∀ (M : Type u) (E : M → M → Prop) (v : Fin n → M),
      @Language.BoundedFormula.Realize setLanguage M (asStructure E) _ _ ψ Empty.elim v ↔
          φ.Holds E v := by
  induction φ with
  | mem i j =>
    refine ⟨.rel (l := 2) MemRel.mem ![.var (.inr i), .var (.inr j)], fun M E v ↦ ?_⟩
    simp only [Formula.Holds, Language.BoundedFormula.Realize]
    show E _ _ ↔ _
    simp
  | eq i j =>
    refine ⟨.equal (.var (.inr i)) (.var (.inr j)), fun M E v ↦ ?_⟩
    simp [Formula.Holds, Language.BoundedFormula.Realize]
  | not φ ih =>
    obtain ⟨ψ, h⟩ := ih
    refine ⟨ψ.not, fun M E v ↦ ?_⟩
    letI := asStructure E
    rw [Language.BoundedFormula.realize_not, h M E]; rfl
  | and φ₁ φ₂ ih₁ ih₂ =>
    obtain ⟨ψ₁, h₁⟩ := ih₁
    obtain ⟨ψ₂, h₂⟩ := ih₂
    refine ⟨ψ₁ ⊓ ψ₂, fun M E v ↦ ?_⟩
    letI := asStructure E
    rw [Language.BoundedFormula.realize_inf, h₁ M E, h₂ M E]; rfl
  | ex φ ih =>
    obtain ⟨ψ, h⟩ := ih
    refine ⟨ψ.ex, fun M E v ↦ ?_⟩
    letI := asStructure E
    rw [Language.BoundedFormula.realize_ex]
    exact exists_congr fun x ↦ h M E _

/-- Separation for every first-order formula of Mathlib, with any number of parameters. -/
theorem separation_mathlib {M : Type u} {E : M → M → Prop} (h : ZFC E) {n : ℕ}
    (φ : setLanguage.Formula (Fin (n + 1))) (p : Fin n → M) (x : M) :
    ∃ z, ∀ u, E u z ↔ E u x ∧
      @Language.Formula.Realize setLanguage M (asStructure E) _ φ
        (Fin.snoc (α := fun _ ↦ M) p u) := by
  obtain ⟨ψ, hψ⟩ := formula_of_mathlib.{u} φ
  have key : ∀ w : Fin (n+1) → M, @Language.Formula.Realize setLanguage M (asStructure E) _ φ w ↔
      ψ.Holds E w := by
    intro w
    refine (hψ M E w default).symm.trans ?_
    have : Fin.append w (default : Fin 0 → M) = w := by funext k; exact Fin.append_left _ _ k
    rw [this]
  simp only [key]
  exact h.separation n ψ p x

/-- Replacement for every first-order formula of Mathlib, with any number of parameters. -/
theorem replacement_mathlib {M : Type u} {E : M → M → Prop} (h : ZFC E) {n : ℕ}
    (φ : setLanguage.Formula (Fin (n + 2))) (p : Fin n → M) (x : M)
    (hf : ∀ u, E u x → ∃! v, @Language.Formula.Realize setLanguage M (asStructure E) _ φ
      (Fin.snoc (α := fun _ ↦ M) (Fin.snoc (α := fun _ ↦ M) p u) v)) :
    ∃ z, ∀ v, E v z ↔ ∃ u, E u x ∧ @Language.Formula.Realize setLanguage M (asStructure E) _ φ
      (Fin.snoc (α := fun _ ↦ M) (Fin.snoc (α := fun _ ↦ M) p u) v) := by
  obtain ⟨ψ, hψ⟩ := formula_of_mathlib.{u} φ
  have key : ∀ w : Fin (n+2) → M, @Language.Formula.Realize setLanguage M (asStructure E) _ φ w ↔
      ψ.Holds E w := by
    intro w
    refine (hψ M E w default).symm.trans ?_
    have : Fin.append w (default : Fin 0 → M) = w := by funext k; exact Fin.append_left _ _ k
    rw [this]
  simp only [key] at hf ⊢
  exact h.replacement n ψ p x hf

/-! ## 2. The conclusion is a first-order sentence -/

/-- Renaming of variables. -/
def rename : {n m : ℕ} → (Fin n → Fin m) → Formula n → Formula m
  | _, _, σ, .mem i j => .mem (σ i) (σ j)
  | _, _, σ, .eq i j => .eq (σ i) (σ j)
  | _, _, σ, .not φ => .not (rename σ φ)
  | _, _, σ, .and φ ψ => .and (rename σ φ) (rename σ ψ)
  | _, m, σ, .ex φ =>
      .ex (rename (Fin.snoc (α := fun _ ↦ Fin (m + 1)) (fun i ↦ (σ i).castSucc) (Fin.last m)) φ)

theorem holds_rename {M : Type u} (E : M → M → Prop) {n : ℕ} (φ : Formula n) :
    ∀ {m : ℕ} (σ : Fin n → Fin m) (w : Fin m → M),
      (rename σ φ).Holds E w ↔ φ.Holds E (fun i ↦ w (σ i)) := by
  induction φ with
  | mem i j => intro m σ w; rfl
  | eq i j => intro m σ w; rfl
  | not φ ih => intro m σ w; simp only [rename, Formula.Holds, ih]
  | and φ ψ ih₁ ih₂ => intro m σ w; simp only [rename, Formula.Holds, ih₁, ih₂]
  | ex φ ih =>
    intro m σ w
    simp only [rename, Formula.Holds, ih]
    refine exists_congr fun x ↦ ?_
    have : (fun i ↦ (Fin.snoc (α := fun _ ↦ M) w x : Fin (m+1) → M)
        ((Fin.snoc (α := fun _ ↦ Fin (m + 1)) (fun i ↦ (σ i).castSucc) (Fin.last m) : Fin (_+1) →
            Fin (m+1)) i))
        = Fin.snoc (α := fun _ ↦ M) (fun i ↦ w (σ i)) x := by
      funext i
      refine Fin.lastCases ?_ (fun i ↦ ?_) i <;> simp
    rw [this]

/-- A property of `n`-tuples, given for all structures `(M,E)`, is first-order: one formula
expresses it in all of them. -/
def IsFirstOrder {n : ℕ} (P : ∀ M : Type u, (M → M → Prop) → (Fin n → M) → Prop) : Prop :=
  ∃ φ : Formula n, ∀ (M : Type u) (E : M → M → Prop) (v : Fin n → M), φ.Holds E v ↔ P M E v

namespace IsFirstOrder
variable {n : ℕ}
theorem mem (i j : Fin n) : IsFirstOrder.{u} (fun M E v ↦ E (v i) (v j)) :=
    ⟨.mem i j, fun _ _ _ ↦ Iff.rfl⟩
theorem eq (i j : Fin n) : IsFirstOrder.{u} (fun M E v ↦ v i = v j) :=
    ⟨.eq i j, fun _ _ _ ↦ Iff.rfl⟩
variable {P Q : ∀ M : Type u, (M → M → Prop) → (Fin n → M) → Prop}
theorem not (h : IsFirstOrder P) : IsFirstOrder (fun M E v ↦ ¬ P M E v) := by
  obtain ⟨φ, h⟩ := h; exact ⟨.not φ, fun M E v ↦ not_congr (h M E v)⟩
theorem and (h : IsFirstOrder P) (h' : IsFirstOrder Q) :
    IsFirstOrder (fun M E v ↦ P M E v ∧ Q M E v) := by
  obtain ⟨φ, h⟩ := h; obtain ⟨ψ, h'⟩ := h'
  exact ⟨.and φ ψ, fun M E v ↦ and_congr (h M E v) (h' M E v)⟩
theorem congr (h : IsFirstOrder P) (e : ∀ M E v, P M E v ↔ Q M E v) : IsFirstOrder Q := by
  obtain ⟨φ, h⟩ := h; exact ⟨φ, fun M E v ↦ (h M E v).trans (e M E v)⟩
theorem or (h : IsFirstOrder P) (h' : IsFirstOrder Q) :
    IsFirstOrder (fun M E v ↦ P M E v ∨ Q M E v) :=
  (h.not.and h'.not).not.congr fun _ _ _ ↦ by tauto
theorem imp (h : IsFirstOrder P) (h' : IsFirstOrder Q) :
    IsFirstOrder (fun M E v ↦ P M E v → Q M E v) :=
  (h.and h'.not).not.congr fun _ _ _ ↦ by tauto
theorem iff (h : IsFirstOrder P) (h' : IsFirstOrder Q) :
    IsFirstOrder (fun M E v ↦ P M E v ↔ Q M E v) :=
  ((h.imp h').and (h'.imp h)).congr fun _ _ _ ↦ by tauto
theorem ex {P : ∀ M : Type u, (M → M → Prop) → (Fin n → M) → M → Prop}
    (h : IsFirstOrder (n := n + 1) (fun M E w ↦ P M E (fun i ↦ w i.castSucc) (w (Fin.last n)))) :
    IsFirstOrder (fun M E v ↦ ∃ x, P M E v x) := by
  obtain ⟨φ, h⟩ := h
  refine ⟨.ex φ, fun M E v ↦ exists_congr fun x ↦ (h M E _).trans ?_⟩
  simp
theorem all {P : ∀ M : Type u, (M → M → Prop) → (Fin n → M) → M → Prop}
    (h : IsFirstOrder (n := n + 1) (fun M E w ↦ P M E (fun i ↦ w i.castSucc) (w (Fin.last n)))) :
    IsFirstOrder (fun M E v ↦ ∀ x, P M E v x) :=
  (ex (P := fun M E v x ↦ ¬ P M E v x) h.not).not.congr fun _ _ _ ↦ by simp
theorem subst {m : ℕ} (h : IsFirstOrder P) (σ : Fin n → Fin m) :
    IsFirstOrder (fun M E w ↦ P M E (fun i ↦ w (σ i))) := by
  obtain ⟨φ, h⟩ := h
  exact ⟨rename σ φ, fun M E w ↦ (holds_rename E φ σ w).trans (h M E _)⟩
theorem exu {P : ∀ M : Type u, (M → M → Prop) → (Fin n → M) → M → Prop}
    (h : IsFirstOrder (n := n + 1) (fun M E w ↦ P M E (fun i ↦ w i.castSucc) (w (Fin.last n)))) :
    IsFirstOrder (fun M E v ↦ ∃! x, P M E v x) := by
  refine ex (and h (all (imp ?_ (eq _ _))))
  have := h.subst (Fin.snoc (α := fun _ ↦ Fin (n+1+1)) (fun i ↦ i.castSucc.castSucc)
      (Fin.last (n+1)))
  refine this.congr fun M E w ↦ ?_
  simp
end IsFirstOrder

syntax "def_step" : tactic
macro_rules | `(tactic| def_step) => `(tactic| apply IsFirstOrder.imp)
macro_rules | `(tactic| def_step) => `(tactic| apply IsFirstOrder.not)
macro_rules | `(tactic| def_step) => `(tactic| apply IsFirstOrder.or)
macro_rules | `(tactic| def_step) => `(tactic| apply IsFirstOrder.and)
macro_rules | `(tactic| def_step) => `(tactic| apply IsFirstOrder.iff)
macro_rules | `(tactic| def_step) => `(tactic| apply IsFirstOrder.ex)
macro_rules | `(tactic| def_step) => `(tactic| apply IsFirstOrder.all)
macro_rules | `(tactic| def_step) => `(tactic| apply IsFirstOrder.exu)
macro_rules | `(tactic| def_step) => `(tactic| exact IsFirstOrder.eq _ _)
macro_rules | `(tactic| def_step) => `(tactic| exact IsFirstOrder.mem _ _)
macro "define" : tactic => `(tactic| repeat' def_step)

variable {n : ℕ}
theorem d_isPair (i j k : Fin n) : IsFirstOrder.{u} (fun M E v ↦ IsPair E (v i) (v j) (v k)) := by
  unfold IsPair; define
macro_rules | `(tactic| def_step) => `(tactic| exact d_isPair _ _ _)
theorem d_rel (i j k : Fin n) : IsFirstOrder.{u} (fun M E v ↦ Rel E (v i) (v j) (v k)) := by
  unfold Rel; define
macro_rules | `(tactic| def_step) => `(tactic| exact d_rel _ _ _)
theorem d_isFunction (i j k : Fin n) :
    IsFirstOrder.{u} (fun M E v ↦ IsFunction E (v i) (v j) (v k)) := by
  unfold IsFunction; define
macro_rules | `(tactic| def_step) => `(tactic| exact d_isFunction _ _ _)
theorem d_injects (i j : Fin n) : IsFirstOrder.{u} (fun M E v ↦ Injects E (v i) (v j)) := by
  unfold Injects; define
macro_rules | `(tactic| def_step) => `(tactic| exact d_injects _ _)
theorem d_isBijection (i j k : Fin n) :
    IsFirstOrder.{u} (fun M E v ↦ IsBijection E (v i) (v j) (v k)) := by
  unfold IsBijection; define
macro_rules | `(tactic| def_step) => `(tactic| exact d_isBijection _ _ _)
theorem d_isTransitive (i : Fin n) : IsFirstOrder.{u} (fun M E v ↦ IsTransitive E (v i)) := by
  unfold IsTransitive; define
macro_rules | `(tactic| def_step) => `(tactic| exact d_isTransitive _)
theorem d_isOrdinal (i : Fin n) : IsFirstOrder.{u} (fun M E v ↦ IsOrdinal E (v i)) := by
  unfold IsOrdinal; define
macro_rules | `(tactic| def_step) => `(tactic| exact d_isOrdinal _)
theorem d_isLimit (i : Fin n) : IsFirstOrder.{u} (fun M E v ↦ IsLimit E (v i)) := by
  unfold IsLimit; define
macro_rules | `(tactic| def_step) => `(tactic| exact d_isLimit _)
theorem d_isOmega (i : Fin n) : IsFirstOrder.{u} (fun M E v ↦ IsOmega E (v i)) := by
  unfold IsOmega; define
macro_rules | `(tactic| def_step) => `(tactic| exact d_isOmega _)
theorem d_isOmega1 (i : Fin n) : IsFirstOrder.{u} (fun M E v ↦ IsOmega1 E (v i)) := by
  unfold IsOmega1; define
macro_rules | `(tactic| def_step) => `(tactic| exact d_isOmega1 _)
theorem d_isCardinal (i : Fin n) : IsFirstOrder.{u} (fun M E v ↦ IsCardinal E (v i)) := by
  unfold IsCardinal; define
macro_rules | `(tactic| def_step) => `(tactic| exact d_isCardinal _)
theorem d_isRegular (i : Fin n) :
    IsFirstOrder.{u} (fun M E v ↦ NoAronszajn.IsRegular E (v i)) := by
  unfold NoAronszajn.IsRegular; define
macro_rules | `(tactic| def_step) => `(tactic| exact d_isRegular _)
theorem isTree_def {M : Type u} (E : M → M → Prop) (T R : M) : IsTree E T R ↔
    (∀ x, E x T → ¬ Rel E R x x) ∧
    (∀ x y z, E x T → E y T → E z T → Rel E R x y → Rel E R y z → Rel E R x z) ∧
    (∀ t x y, E t T → E x T → E y T → Rel E R x t → Rel E R y t →
      Rel E R x y ∨ x = y ∨ Rel E R y x) ∧
    (∀ t s, E t T → (∃ x, E x s) → (∀ x, E x s → E x T ∧ Rel E R x t) →
      ∃ x, E x s ∧ ∀ y, E y s → ¬ Rel E R y x) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4⟩, fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩⟩
theorem d_isTree (i j : Fin n) : IsFirstOrder.{u} (fun M E v ↦ IsTree E (v i) (v j)) := by
  simp only [isTree_def]; define
macro_rules | `(tactic| def_step) => `(tactic| exact d_isTree _ _)
theorem d_hasHeight (i j k l : Fin n) :
    IsFirstOrder.{u} (fun M E v ↦ HasHeight E (v i) (v j) (v k) (v l)) := by
  unfold HasHeight; define
macro_rules | `(tactic| def_step) => `(tactic| exact d_hasHeight _ _ _ _)
theorem d_isKTree (i j k : Fin n) :
    IsFirstOrder.{u} (fun M E v ↦ IsKTree E (v i) (v j) (v k)) := by
  unfold IsKTree; define
macro_rules | `(tactic| def_step) => `(tactic| exact d_isKTree _ _ _)
theorem d_isCofinalBranch (i j k l : Fin n) :
    IsFirstOrder.{u} (fun M E v ↦ IsCofinalBranch E (v i) (v j) (v k) (v l)) := by
  unfold IsCofinalBranch; define
macro_rules | `(tactic| def_step) => `(tactic| exact d_isCofinalBranch _ _ _ _)
theorem d_isAronszajn (i j k : Fin n) :
    IsFirstOrder.{u} (fun M E v ↦ IsAronszajn E (v i) (v j) (v k)) := by
  unfold IsAronszajn; define
macro_rules | `(tactic| def_step) => `(tactic| exact d_isAronszajn _ _ _)

/-- The conclusion is one first-order sentence, evaluated in `(M,E)`. -/
theorem conclusion_first_order : ∃ φ : Formula 0, ∀ (M : Type u) (E : M → M → Prop) (v : Fin 0 → M),
    φ.Holds E v ↔ NoAronszajnTreesAboveOmega1 E := by
  have : IsFirstOrder.{u} (n := 0) (fun M E v ↦ NoAronszajnTreesAboveOmega1 E) := by
    unfold NoAronszajnTreesAboveOmega1; define
  exact this

end NoAronszajnTests
