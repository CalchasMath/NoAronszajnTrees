module

public import NoAronszajn.Statement

/-!
# Formulas

The statement of the main theorem speaks about a set M with a binary relation E which satisfies the
axioms of ZFC. Two of these axioms are schemata: Separation and Replacement are required for all
formulas. So whenever we use them inside a model we have to know that a certain predicate is given
by a formula. Moreover, at the end of the proof we pass from a large model to a small one, and there
we have to know that one and the same formula gives a certain predicate in both models.

**The idea.** Nobody wants to write down such formulas. Let (M,E) and (N,D) be two sets with binary
relations, let P be a predicate of n variables on M, and let Q be a predicate of n variables on N.
We say that P and Q are given by one formula if there is a formula which defines P in (M,E) and Q in
(N,D). If P and Q are written down in the same way, the one with E and the other one with D, then it
is clear that they are given by one formula. The tactic `one_formula` verifies this. It follows the
way in which P and Q are built up from the relations and from equality by connectives and
quantifiers, and it unfolds definitions where it is necessary. So no formula has to be written down
in this development. If the two structures are the same and P = Q, then we simply say that P is
definable.

## Main definitions

* `OneFormula`: two predicates are given by one formula.

## Main results

* `OneFormula.and`, `OneFormula.ex` and so on: the predicates which are given by one formula are
  closed under connectives and quantifiers.
* `OneFormula.isPair`, `OneFormula.hasHeight` and so on: the notions of the statement are given by
  one formula in all structures.
-/

@[expose] public section

universe v w

namespace NoAronszajn

/-! ### Predicates which are given by one formula

We begin with a substitution of variables. After that the closure properties are obvious.
-/

section
variable {M : Type v} {N : Type w} {E : M → M → Prop} {D : N → N → Prop}

/-- The formula in which the variable x_i is replaced by the variable with the number f i. -/
def Formula.rename : {n m : ℕ} → Formula n → (Fin n → Fin m) → Formula m
  | _, _, .mem i j, f => .mem (f i) (f j)
  | _, _, .eq i j, f => .eq (f i) (f j)
  | _, _, .not φ, f => .not (φ.rename f)
  | _, _, .and φ ψ, f => .and (φ.rename f) (ψ.rename f)
  | _, m, .ex φ, f => .ex (φ.rename (Fin.snoc (α := fun _ ↦ Fin (m + 1)) (fun i ↦ (f i).castSucc)
      (Fin.last m)))

/-- After this substitution φ holds at v if and only if φ itself holds at the sequence of the
elements v (f i). -/
theorem Formula.holds_rename {n m : ℕ} (φ : Formula n) (f : Fin n → Fin m) (v : Fin m → M) :
    (φ.rename f).Holds E v ↔ φ.Holds E fun i ↦ v (f i) := by
  induction φ generalizing m with
  | mem i j => rfl
  | eq i j => rfl
  | not φ ih => exact not_congr (ih f v)
  | and φ ψ ih ih' => exact and_congr (ih f v) (ih' f v)
  | ex φ ih =>
    refine exists_congr fun x ↦ (ih _ _).trans (iff_of_eq (congrArg _ (funext fun i ↦ ?_)))
    refine Fin.lastCases ?_ (fun i ↦ ?_) i <;> simp

/-- Say that a predicate P of n variables on M and a predicate Q of n variables on N are given by
one formula if and only if there is a formula which defines P in (M,E) and Q in (N,D). -/
def OneFormula (E : M → M → Prop) (D : N → N → Prop) (n : ℕ) (P : (Fin n → M) → Prop)
    (Q : (Fin n → N) → Prop) : Prop :=
  ∃ φ : Formula n, (∀ v, φ.Holds E v ↔ P v) ∧ ∀ v, φ.Holds D v ↔ Q v

namespace OneFormula
variable {n k : ℕ} {P P' : (Fin n → M) → Prop} {Q Q' : (Fin n → N) → Prop}

/-- The two relations are given by one formula. -/
theorem mem (i j : Fin n) : OneFormula E D n (fun v ↦ E (v i) (v j)) fun v ↦ D (v i) (v j) :=
  ⟨.mem i j, fun _ ↦ .rfl, fun _ ↦ .rfl⟩

/-- The same is true for equality. -/
theorem eq (i j : Fin n) : OneFormula E D n (fun v ↦ v i = v j) fun v ↦ v i = v j :=
  ⟨.eq i j, fun _ ↦ .rfl, fun _ ↦ .rfl⟩

/-- If two predicates are given by one formula, then so are their negations. -/
theorem not (h : OneFormula E D n P Q) : OneFormula E D n (fun v ↦ ¬P v) fun v ↦ ¬Q v := by
  obtain ⟨φ, a, b⟩ := h
  exact ⟨.not φ, fun v ↦ not_congr (a v), fun v ↦ not_congr (b v)⟩

/-- The same is true for conjunctions. -/
theorem and (h : OneFormula E D n P Q) (h' : OneFormula E D n P' Q') :
    OneFormula E D n (fun v ↦ P v ∧ P' v) fun v ↦ Q v ∧ Q' v := by
  obtain ⟨φ, a, b⟩ := h
  obtain ⟨φ', a', b'⟩ := h'
  exact ⟨.and φ φ', fun v ↦ and_congr (a v) (a' v), fun v ↦ and_congr (b v) (b' v)⟩

/-- The same is true for implications. -/
theorem imp (h : OneFormula E D n P Q) (h' : OneFormula E D n P' Q') :
    OneFormula E D n (fun v ↦ P v → P' v) fun v ↦ Q v → Q' v := by
  simpa only [not_and_not_right] using (h.and h'.not).not

/-- The same is true for disjunctions. -/
theorem or (h : OneFormula E D n P Q) (h' : OneFormula E D n P' Q') :
    OneFormula E D n (fun v ↦ P v ∨ P' v) fun v ↦ Q v ∨ Q' v := by
  simpa only [or_iff_not_imp_left] using h.not.imp h'

/-- The same is true for equivalences. -/
theorem iff (h : OneFormula E D n P Q) (h' : OneFormula E D n P' Q') :
    OneFormula E D n (fun v ↦ (P v ↔ P' v)) fun v ↦ (Q v ↔ Q' v) := by
  simpa only [iff_def] using (h.imp h').and (h'.imp h)

/-- The same is true for existential quantification over the last variable. -/
theorem ex {P : (Fin n → M) → M → Prop} {Q : (Fin n → N) → N → Prop}
    (h : OneFormula E D (n + 1) (fun v ↦ P (fun i ↦ v i.castSucc) (v (Fin.last n)))
      fun v ↦ Q (fun i ↦ v i.castSucc) (v (Fin.last n))) :
    OneFormula E D n (fun v ↦ ∃ x, P v x) fun v ↦ ∃ x, Q v x := by
  obtain ⟨φ, a, b⟩ := h
  exact ⟨.ex φ, fun v ↦ exists_congr fun x ↦ by simpa using a (Fin.snoc (α := fun _ ↦ M) v x),
    fun v ↦ exists_congr fun x ↦ by simpa using b (Fin.snoc (α := fun _ ↦ N) v x)⟩

/-- The same is true for universal quantification over the last variable. -/
theorem all {P : (Fin n → M) → M → Prop} {Q : (Fin n → N) → N → Prop}
    (h : OneFormula E D (n + 1) (fun v ↦ P (fun i ↦ v i.castSucc) (v (Fin.last n)))
      fun v ↦ Q (fun i ↦ v i.castSucc) (v (Fin.last n))) :
    OneFormula E D n (fun v ↦ ∀ x, P v x) fun v ↦ ∀ x, Q v x := by
  simpa only [not_exists_not] using (ex (P := fun v x ↦ ¬P v x) (Q := fun v x ↦ ¬Q v x) h.not).not

/-- We may substitute variables for the variables of two predicates which are given by one formula.
-/
theorem comp {P : (Fin k → M) → Prop} {Q : (Fin k → N) → Prop} (h : OneFormula E D k P Q)
    (f : Fin k → Fin n) :
    OneFormula E D n (fun v ↦ P fun i ↦ v (f i)) fun v ↦ Q fun i ↦ v (f i) := by
  obtain ⟨φ, a, b⟩ := h
  exact ⟨φ.rename f, fun v ↦ (φ.holds_rename f v).trans (a _),
    fun v ↦ (φ.holds_rename f v).trans (b _)⟩

end OneFormula

/-- One step of the tactic `one_formula`. -/
macro "one_formula_step" : tactic => `(tactic| first
  | assumption
  | exact OneFormula.mem _ _ | exact OneFormula.eq _ _
  | apply OneFormula.and | apply OneFormula.or | apply OneFormula.iff | apply OneFormula.not
  | apply OneFormula.imp | apply OneFormula.ex | apply OneFormula.all)

/-- The tactic `one_formula` proves that two predicates are given by one formula, if they are
written down in the same way with the two relations, equality, connectives and quantifiers.
Definitions are unfolded. The tactic `one_formula [h₁, h₂]` first tries to apply h₁ and h₂. -/
syntax "one_formula" (" [" term,* "]")? : tactic

macro_rules
  | `(tactic| one_formula) => `(tactic| repeat' one_formula_step)
  | `(tactic| one_formula [$ts,*]) =>
    `(tactic| repeat' (first | (first $[| exact $ts]*) | one_formula_step))

-- The definition of a tree, written as a conjunction.
mk_iff_of_inductive_prop NoAronszajn.IsTree NoAronszajn.isTree_iff

namespace OneFormula
variable {n : ℕ}

/-- The statement that p is the ordered pair of a and b is given by one formula in all structures.
-/
theorem isPair (p a b : Fin n) :
    OneFormula E D n (fun v ↦ IsPair E (v p) (v a) (v b)) fun v ↦ IsPair D (v p) (v a) (v b) := by
  one_formula

/-- The same is true for the statement that the pair of a and b belongs to r. -/
theorem rel (r a b : Fin n) :
    OneFormula E D n (fun v ↦ Rel E (v r) (v a) (v b)) fun v ↦ Rel D (v r) (v a) (v b) := by
  one_formula [isPair _ _ _]

/-- The same is true for the statement that f is a function from a to b. -/
theorem isFunction (f a b : Fin n) : OneFormula E D n (fun v ↦ IsFunction E (v f) (v a) (v b))
    fun v ↦ IsFunction D (v f) (v a) (v b) := by
  one_formula [isPair _ _ _, rel _ _ _]

/-- The same is true for the statement that f is a bijection of a onto b. -/
theorem isBijection (f a b : Fin n) : OneFormula E D n (fun v ↦ IsBijection E (v f) (v a) (v b))
    fun v ↦ IsBijection D (v f) (v a) (v b) := by
  one_formula [isFunction _ _ _, rel _ _ _]

/-- The same is true for the statement that there is an injective function from a to b. -/
theorem injects (a b : Fin n) :
    OneFormula E D n (fun v ↦ Injects E (v a) (v b)) fun v ↦ Injects D (v a) (v b) := by
  one_formula [isFunction _ _ _, rel _ _ _]

/-- The same is true for the statement that a is an ordinal. -/
theorem isOrdinal (a : Fin n) :
    OneFormula E D n (fun v ↦ IsOrdinal E (v a)) fun v ↦ IsOrdinal D (v a) := by
  one_formula

/-- The same is true for the statement that the node t of the tree (T,R) has the height a. -/
theorem hasHeight (T R t a : Fin n) : OneFormula E D n
    (fun v ↦ HasHeight E (v T) (v R) (v t) (v a)) fun v ↦ HasHeight D (v T) (v R) (v t) (v a) := by
  one_formula [isOrdinal _, isBijection _ _ _, rel _ _ _]

/-- The same is true for the statement that (T,R) is a tree. -/
theorem isTree (T R : Fin n) :
    OneFormula E D n (fun v ↦ IsTree E (v T) (v R)) fun v ↦ IsTree D (v T) (v R) := by
  simp only [isTree_iff]
  one_formula [rel _ _ _]

end OneFormula

end

end NoAronszajn
