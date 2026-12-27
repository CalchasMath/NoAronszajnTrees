module

public import NoAronszajn.BooleanExtensions.ProductsOfAmalgams
public import NoAronszajn.Forcing.TwoStepIterations
public import NoAronszajn.LargeCardinals.VopenkaPrinciple

/-!
# How an embedding acts on the data of a run

The measure of TerminalForcing/OneStep is defined from the action of an elementary embedding on a
product of algebras. In this chapter we say which embedding we take, and what it does.

A run takes place at a cardinal t. What do we have there? There is a partial ordering R ∗ V, where R
is everything which comes before t, and V is forced to be <t-directed closed. The base B of the run
is its completion. For each of the dense sets which the run has to take care of, there is an index
set H, and there is a product of amalgams over B as in TerminalForcing/Candidates. Finally, some
elements of the products are labelled by the ordinals below t. We call all this the data at t
(`DataAt`). At a larger cardinal r we have data of the same kind, and we want to map the data at t
to the data at r.

**The idea.** We make a list of types and a list of operations, once and for all. The types are B, R
∗ V and R, and for every dense set the set H and the product. The operations are, among others, the
Boolean operations of these algebras, the ordering of R ∗ V, the function which sends an element b
of B to the set of all conditions which force b, and the functions which belong to a product: the
homomorphism from B, the diagonal union, and the element which the tables assign to a function from
H to B. So the data at all cardinals t together are a family of types in the sense of
LargeCardinals/VopenkaPrinciple. The theorem of that chapter gives two cardinals t < r and maps from
the types at t to those at r which respect all operations of the list. In particular we obtain a
homomorphism between the two bases and a homomorphism between the two products.

In the usual applications one starts with an embedding and asks what it does to a given structure.
We cannot do this, because our products depend on dense sets of conditions, and the embedding has to
be chosen after them. This is why we have to consider all cardinals t at the same time. Whatever
choices were necessary in order to define the data, they have been made before we ask for t and r.

Two points need an argument. First, the homomorphism between the products has to preserve joins of
fewer than t elements. Such elements can be enumerated by the ordinals below some α < t. The
function which sends a sequence of length t to the sequence of the joins of its initial segments is
in our list, and α is not moved. Secondly, the conditions of R are coded by bounded sets of ordinals
below t, and such a set is not moved either. Suppose now that the part before r projects to R ∗ V,
as will be the case for the initial segments of an iteration. Then every condition u before r
extends the first coordinate of the image of its projection. With this observation the master
condition argument of TerminalForcing/PlacesForRuns will begin.

## Main definitions

* `OneStep.PosetAt`: the partial ordering at one cardinal, everything before it followed by one
  directed closed forcing.
* `OneStep.ProjectsToEarlier`: the part before a larger cardinal projects to the whole partial
  ordering at the smaller one.
* `OneStep.DataAt`: the data at one cardinal.
* `OneStep.StepBase`, `OneStep.StepConstant`: the names of the types and of the operations.
* `OneStep.DataAt.jump`, `OneStep.DataAt.carry`, `OneStep.DataAt.push`: the maps between the bases,
  between the products, and between the partial orderings.

## Main results

* `OneStep.DataAt.carry_base`, `OneStep.DataAt.carry_answer`, `OneStep.DataAt.carry_tags`: the
  homomorphism between the products respects the operations.
* `OneStep.DataAt.carry_gather`: at a coordinate whose set s consists of the images of the elements
  of H, the image of a diagonal union is a join.
* `OneStep.DataAt.carry_preservesSmallJoins`: it preserves joins of fewer than t elements.
* `OneStep.DataAt.le_push`: a condition before r extends the first coordinate of the image of its
  projection.
-/

@[expose] public section

open Cardinal Set Order TauCeti.Forcing
open scoped Classical
universe u
noncomputable section

namespace TreeProperty

namespace TypeEmbedding

/-- A map between complete Boolean algebras which respects meets and complements is a homomorphism.
-/
def boundedLatticeHom {A B : Type u} [CompleteBooleanAlgebra A] [CompleteBooleanAlgebra B]
    (f : A → B) (inf : ∀ x y, f (x ⊓ y) = f x ⊓ f y) (compl : ∀ x, f xᶜ = (f x)ᶜ) :
    BoundedLatticeHom A B :=
  have sup (x y) : f (x ⊔ y) = f x ⊔ f y := by
    rw [← compl_compl (x ⊔ y), compl_sup, compl, inf, compl, compl, compl_inf, compl_compl,
      compl_compl]
  { toFun := f
    map_inf' := inf
    map_sup' := sup
    map_top' := by rw [← sup_compl_eq_top (x := (⊤ : A)), sup, compl, sup_compl_eq_top]
    map_bot' := by rw [← inf_compl_eq_bot (a := (⊤ : A)), inf, compl, inf_compl_eq_bot] }

end TypeEmbedding

namespace OneStep

/-- The partial ordering R ∗ V at the cardinal κ. Here R is the part before κ, and its conditions
are coded by bounded sets of ordinals below κ; V is an R-name for a partial ordering which is forced
to be <κ-directed closed. -/
structure PosetAt (κ : Cardinal.{u}) where
  /-- The part before κ. -/
  R : Type u
  [pre : Preorder R]
  code : R → Set Ordinal.{u}
  inj : Function.Injective code
  low : ∀ x, ∃ a < κ.ord, ∀ y ∈ code x, y < a
  X : Type u
  V : Iterations.PosetName R X
  tail : V.IsDirectedClosed κ

attribute [instance] PosetAt.pre

/-- The connection between the partial orderings at κ and at a larger cardinal r. The part before r
projects to the whole partial ordering at κ. Moreover, every condition n before κ has a copy `pad n`
before r with the same code, and every condition u before r extends the copy of the first coordinate
of its projection. -/
structure ProjectsToEarlier {κ r : Cardinal.{u}} (p : PosetAt κ) (q : PosetAt r) where
  π : Posets.Projection q.R p.V.TwoStep
  pad : p.R → q.R
  same : ∀ n, q.code (pad n) = p.code n
  below : ∀ u, u ≤ pad (π u).1

/-- The data at the cardinal t, for a set A of numbers of dense sets. -/
structure DataAt (A : Type u) (t : Cardinal.{u}) where
  place : PosetAt t
  /-- The base. -/
  B : Type u
  [alg : CompleteBooleanAlgebra B]
  completion : CompletionMap place.V.TwoStep B
  /-- The index sets of the diagonal unions. -/
  H : A → Type u
  /-- The index sets of the old conditions. -/
  Y : A → Type u
  /-- The old conditions with their amalgams, which give the products. -/
  arms : ∀ a, Y a → Arm B
  /-- The elements of the products which are labelled by the ordinals below t. -/
  tags : ∀ a, t.ord.ToType → Arm.Product (arms a) (H a)

attribute [instance] DataAt.alg

/-- The names of the base types. -/
inductive StepBase (A : Type u) : Type u
  | base | poset | root
  | points (a : A)
  | product (a : A)

/-- The names of the constants. -/
inductive StepConstant (A : Type u) : Type u
  | inf | compl | forced | below | first | code | cut
  | prodInf (a : A) | prodCompl (a : A) | embed (a : A) | join (a : A) | answer (a : A)
  | gather (a : A) | tag (a : A)

/-- There are fewer than κ base types, if A has fewer than κ elements. -/
theorem StepBase.mk_lt {A : Type u} {κ : Cardinal.{u}} (inf : ℵ₀ < κ) (few : #A < κ) :
    #(StepBase A) < κ := by
  refine Vopenka.mk_lt_of_name inf few (fun
    | .base => (⟨0⟩, none) | .poset => (⟨1⟩, none) | .root => (⟨2⟩, none)
    | .points a => (⟨3⟩, some a) | .product a => (⟨4⟩, some a)) ?_
  rintro (_ | _ | _ | _ | _) (_ | _ | _ | _ | _) h <;> simp_all

/-- There are fewer than κ constants, if A has fewer than κ elements. -/
theorem StepConstant.mk_lt {A : Type u} {κ : Cardinal.{u}} (inf : ℵ₀ < κ) (few : #A < κ) :
    #(StepConstant A) < κ := by
  refine Vopenka.mk_lt_of_name inf few (fun
    | .inf => (⟨0⟩, none) | .compl => (⟨1⟩, none) | .forced => (⟨2⟩, none) | .below => (⟨3⟩, none)
    | .first => (⟨4⟩, none) | .code => (⟨5⟩, none) | .cut => (⟨6⟩, none)
    | .prodInf a => (⟨7⟩, some a) | .prodCompl a => (⟨8⟩, some a) | .embed a => (⟨9⟩, some a)
    | .join a => (⟨10⟩, some a) | .answer a => (⟨11⟩, some a) | .gather a => (⟨12⟩, some a)
    | .tag a => (⟨13⟩, some a)) ?_
  rintro (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _)
    (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) h <;> simp_all

open SimpleType StepBase in
/-- The types of the constants. -/
def StepConstant.type {A : Type u} : StepConstant A → SimpleType (StepBase A)
  | .inf => .fn (.base base) (.fn (.base base) (.base base))
  | .compl => .fn (.base base) (.base base)
  | .forced => .fn (.base base) (.set (.base poset))
  | .below => .fn (.base poset) (.set (.base poset))
  | .first => .fn (.base poset) (.base root)
  | .code => .fn (.base root) (.set .ordinal)
  | .cut => .fn (.set .ordinal) (.fn .ordinal (.set .ordinal))
  | .prodInf a => .fn (.base (product a)) (.fn (.base (product a)) (.base (product a)))
  | .prodCompl a => .fn (.base (product a)) (.base (product a))
  | .embed a => .fn (.base base) (.base (product a))
  | .join a => .fn (.fn .ordinal (.base (product a))) (.fn .ordinal (.base (product a)))
  | .answer a => .fn (.fn (.base (points a)) (.base base)) (.base (product a))
  | .gather a => .fn (.fn (.base (points a)) (.base (product a))) (.base (product a))
  | .tag a => .fn .ordinal (.base (product a))

namespace DataAt
variable {A : Type u} {t r : Cardinal.{u}} (D : DataAt A t)

/-- The product which belongs to a. -/
abbrev Product (a : A) := Arm.Product (D.arms a) (D.H a)

/-- The base types at t. -/
@[reducible] def X : StepBase A → Type u
  | .base => D.B
  | .poset => D.place.V.TwoStep
  | .root => D.place.R
  | .points a => D.H a
  | .product a => D.Product a

/-- The constants at t. -/
def val : ∀ k : StepConstant A, k.type.El t D.X
  | .inf => fun x y : D.B ↦ x ⊓ y
  | .compl => fun x : D.B ↦ xᶜ
  | .forced => fun b ↦ {w | D.completion w ≤ b}
  | .below => fun w : D.place.V.TwoStep ↦ Iic w
  | .first => fun w ↦ w.1
  | .code => fun x ↦ {y : t.ord.ToType | y.toOrd.val ∈ D.place.code x}
  | .cut => fun (s : Set t.ord.ToType) a ↦ {y | y ∈ s ∧ y < a}
  | .prodInf a => fun x y : D.Product a ↦ x ⊓ y
  | .prodCompl a => fun x : D.Product a ↦ xᶜ
  | .embed a => fun b ↦ Arm.base (D.arms a) (D.H a) b
  | .join a => fun (g : t.ord.ToType → D.Product a) α ↦ ⨆ β : Iio α, g β
  | .answer a => Arm.answer (D.arms a) (D.H a)
  | .gather a => Arm.gather (D.arms a) (D.H a)
  | .tag a => D.tags a

variable {D} {D' : DataAt A r} (j : TypeEmbedding t r D.X D'.X)
  (h : ∀ k, j.map (D.val k) = D'.val k)

/-- The homomorphism between the bases. -/
def jump : BoundedLatticeHom D.B D'.B :=
  TypeEmbedding.boundedLatticeHom (j.map (σ := .base .base)) (j.map_two (h .inf))
    (j.map_one (h .compl))

/-- The homomorphism between the products. -/
def carry (a : A) : BoundedLatticeHom (D.Product a) (D'.Product a) :=
  TypeEmbedding.boundedLatticeHom (j.map (σ := .base (.product a))) (j.map_two (h (.prodInf a)))
    (j.map_one (h (.prodCompl a)))

/-- The map between the partial orderings. -/
def push : D.place.V.TwoStep → D'.place.V.TwoStep := j.map (σ := .base .poset)

/-- The two homomorphisms commute with the homomorphisms from the bases to the products. -/
theorem carry_base (a : A) (b : D.B) :
    carry j h a (Arm.base (D.arms a) (D.H a) b) = Arm.base (D'.arms a) (D'.H a) (jump j h b) :=
  j.map_one (h (.embed a)) b

include h in
/-- The map between the partial orderings respects the ordering. -/
theorem push_mono : Monotone (push j) := fun v w l ↦
  (j.map_one (h .below) w).le ((j.map_mem (σ := .base .poset) (Iic w) v).mpr l)

/-- If the condition w forces the element b of the base, then the image of w forces the image of b.
-/
theorem push_le_jump {w : D.place.V.TwoStep} {b : D.B} (l : D.completion w ≤ b) :
    D'.completion (push j w) ≤ jump j h b :=
  (j.map_one (h .forced) b).le ((j.map_mem (σ := .base .poset) {w | D.completion w ≤ b} w).mpr l)

/-- The homomorphism between the products sends the element with the label i to the element whose
label is the image of i. -/
theorem carry_tags (a : A) (i : t.ord.ToType) :
    carry j h a (D.tags a i) = D'.tags a (j.map (σ := .ordinal) i) :=
  j.map_one (h (.tag a)) i

/-- It sends the answer which belongs to a function c to the answer which belongs to the image of c.
-/
theorem carry_answer (a : A) (c : D.H a → D.B) :
    carry j h a (Arm.answer (D.arms a) (D.H a) c) =
      Arm.answer (D'.arms a) (D'.H a) (j.map (σ := .fn (.base (.points a)) (.base .base)) c) :=
  j.map_one (h (.answer a)) c

/-- Consider a coordinate for which the set s consists of the images of all elements of H. There the
image of the diagonal union of g is the join of the images of all g i. In the theory of supercompact
cardinals this corresponds to evaluation at the seed. -/
theorem carry_gather (a : A) (g : D.H a → D.Product a) {y : D'.Y a}
    (s : (D'.arms a y).Sheet (D'.H a)) (tr : s.trace = range (j.map (σ := .base (.points a)))) :
    carry j h a (Arm.gather (D.arms a) (D.H a) g) ⟨y, s⟩ = ⨆ i, carry j h a (g i) ⟨y, s⟩ := by
  let G : D'.H a → D'.Product a := j.map (σ := .fn (.base (.points a)) (.base (.product a))) g
  have e : carry j h a (Arm.gather (D.arms a) (D.H a) g) = Arm.gather (D'.arms a) (D'.H a) G :=
    j.map_one (h (.gather a)) g
  have at_ (i : D.H a) : G (j.map (σ := .base (.points a)) i) = carry j h a (g i) :=
    (j.map_app (σ := .base (.points a)) (τ := .base (.product a)) g i).symm
  rw [e]
  change (⨆ i, Arm.atTag (D'.arms a) (D'.H a) i ⊓ G i) ⟨y, s⟩ = _
  rw [iSup_apply]
  refine le_antisymm (iSup_le fun i ↦ ?_) (iSup_le fun i ↦ ?_)
  · change (if i ∈ s.trace then ⊤ else ⊥) ⊓ G i ⟨y, s⟩ ≤ _
    split
    next hi =>
      obtain ⟨i, rfl⟩ := tr ▸ hi
      rw [at_, top_inf_eq]
      exact le_iSup (fun i ↦ carry j h a (g i) ⟨y, s⟩) i
    · rw [bot_inf_eq]
      exact bot_le
  · refine le_iSup_of_le (j.map (σ := .base (.points a)) i) ?_
    change _ ≤ (if _ ∈ s.trace then ⊤ else ⊥) ⊓ G _ ⟨y, s⟩
    rw [tr, ite_eq_left (mem_range_self i), at_, top_inf_eq]

include h in
/-- Let the part before r project to the whole partial ordering at t. Then every condition u before
r extends the first coordinate of the image of its projection. For the conditions before t are coded
by bounded sets of ordinals below t, and so they are not moved. -/
theorem le_push (w : ProjectsToEarlier D.place D'.place) (u : D'.place.R) :
    u ≤ (push j (w.π u)).1 := by
  let p := (w.π u).1
  let q : D'.place.R := j.map (σ := .base .root) p
  have fst : q = (push j (w.π u)).1 := j.map_one (h .first) (w.π u)
  let c : Set t.ord.ToType := {y | y.toOrd.val ∈ D.place.code p}
  let c' : Set r.ord.ToType := j.map (σ := .set .ordinal) c
  have hc : c' = {y | y.toOrd.val ∈ D'.place.code q} := j.map_one (h .code) p
  obtain ⟨a, ha, bound⟩ := D.place.low p
  let α : t.ord.ToType := .mk ⟨a, ha⟩
  have cut : c = {y | y ∈ c ∧ y < α} := Set.ext fun y ↦
    ⟨fun hy ↦ ⟨hy, toOrd_lt.mp (by simpa [α] using bound _ hy)⟩, And.left⟩
  have cut' : c' = {y | y ∈ c' ∧ y < j.map (σ := .ordinal) α} :=
    (congrArg (j.map (σ := .set .ordinal)) cut).trans (j.map_two (h .cut) c α)
  have code : D'.place.code q = D.place.code p := by
    refine Set.ext fun y ↦ ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩
    · obtain ⟨a', ha', b'⟩ := D'.place.low q
      let y' : r.ord.ToType := .mk ⟨y, (b' y hy).trans ha'⟩
      have hy' : y'.toOrd.val = y := by simp [y']
      have m : y' ∈ c' := by rw [hc, mem_ofPred, hy']; exact hy
      rw [cut'] at m
      obtain ⟨β, _, e⟩ := j.lt_map_ordinal.mp m.2
      rw [← hy', ← e, j.map_ordinal]
      exact (j.map_mem (σ := .ordinal) c β).mp (e ▸ m.1)
    · let β : t.ord.ToType := .mk ⟨y, (bound y hy).trans ha⟩
      have hβ : β.toOrd.val = y := by simp [β]
      have m : j.map (σ := .ordinal) β ∈ c' :=
        (j.map_mem (σ := .ordinal) c β).mpr (show β.toOrd.val ∈ _ from hβ ▸ hy)
      rw [hc, mem_ofPred, j.map_ordinal, hβ] at m
      exact m
  rw [← fst, D'.place.inj (code.trans (w.same p).symm)]
  exact w.below u

/-- The homomorphism between the products preserves joins of fewer than t elements. -/
theorem carry_preservesSmallJoins (a : A) : InverseLimits.PreservesSmallJoins t (carry j h a) := by
  intro I few f
  obtain ⟨α, i, onto⟩ := TypeEmbedding.exists_enumeration few
  let g (β : t.ord.ToType) : D.Product a := if l : β < α then f (i ⟨β, l⟩) else ⊥
  have hg (β : Iio α) : g β = f (i β) := dite_eq_left β.property
  rw [show (⨆ x, f x) = ⨆ β : Iio α, g β by simp only [hg]; exact (onto.iSup_comp f).symm]
  refine (j.map_two (h (.join a)) g α).trans (le_antisymm (iSup_le fun y ↦ ?_) (iSup_le fun x ↦ ?_))
  · obtain ⟨β, l, e⟩ := j.lt_map_ordinal.mp y.property
    rw [← e, ← j.map_app (σ := .ordinal) (τ := .base (.product a)) g β, hg ⟨β, l⟩]
    exact le_iSup (fun x ↦ carry j h a (f x)) _
  · obtain ⟨β, rfl⟩ := onto x
    refine le_iSup_of_le ⟨_, j.lt_map_ordinal.mpr ⟨β, β.property, rfl⟩⟩ ?_
    rw [← j.map_app (σ := .ordinal) (τ := .base (.product a)) g β, hg β]
    rfl

end DataAt
end OneStep
end TreeProperty
