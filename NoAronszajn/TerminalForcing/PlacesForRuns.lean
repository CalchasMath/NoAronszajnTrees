module

public import NoAronszajn.TerminalForcing.ActionOfAnEmbedding
public import NoAronszajn.TerminalForcing.DecidingDenseSets
public import NoAronszajn.TerminalForcing.OneStep

/-!
# Places for runs, and what remains to be proved

Two tasks are left. We still have to find the steps of a run: given a dense set D and an algebra X
which the run has reached over its base B, we need a homomorphism back to X from the product P over
the candidates for D. And we have to say precisely what our construction requires of the global
iteration, so that the rest of the proof can forget about conditions and dense sets.

Let us recall what we have. A run takes place at a cardinal t. (It was called c when we defined
runs, and κ in TerminalForcing/OneStep.) By TerminalForcing/OneStep there is a step if P and X can
be compared below every nonzero x in X. To this end we use a larger cardinal r and the product Q
over the candidates for D at r. By TerminalForcing/ActionOfAnEmbedding an embedding j with critical
point t and j(t) = r gives us a homomorphism from P to Q, provided that j respects the data at t and
at r. On the other hand X is itself a condition below x, so it has an extension in D, and if r is
large enough, then this extension is a candidate at r. In other words, some factor of Q contains an
extension of X↾x.

It remains to see that the two fit together, and for this we have to compare the bases. There are
two ways from the base B at t to the base B' at r. One is the action of j, the other is the complete
embedding which belongs to the system of bases. At the factor of Q which belongs to x, the product P
sees B in the first way, and the algebra X sees it in the second way. The two homomorphisms are
different, and all we can hope for is a nonzero element below which they agree. Fortunately, this is
all we need.

**The idea.** This is a master condition argument. The base B is the completion of a two-step
iteration R ∗ V, where R is everything which comes before t, and V is forced to be <t-directed
closed. In the same way B' is the completion of R' ∗ V', and since t comes before r, there is a
projection from R' to R ∗ V. The conditions of R are not moved by j. Hence j sends a condition of R
∗ V to a pair whose first coordinate we know, and whose second coordinate is a condition of V'. We
obtain fewer than r conditions of V' in this way. A generic filter for R' induces one for R ∗ V, and
the conditions of V' which come from its members are directed. Since V' is forced to be <r-directed
closed, there is one condition g below all of them. A condition of the form (u,g) then lies below
the image under j of the projection of u, and from this one reads off that the two homomorphisms
agree below the join of all conditions (u,g). The reader should note what is not needed here. We
lift the embedding only to the extension by the base. The algebra X, of which we know next to
nothing, need not be lifted at all, because by density an extension of it is already present at r.

The cardinals t and r are chosen last. Let δ dense sets be given. For all cardinals t at which a run
may take place we consider, at the same time, the candidates for these dense sets, and we form the
products. We also note for every t a cardinal below κ which bounds the size of R ∗ V and the data of
the extensions which we shall need. Only then do we appeal to Vopěnka's principle. It gives two such
cardinals t < r and an embedding j from the data at t to the data at r, where the bound for t is
less than r. The dense sets are arbitrary subsets of the terminal forcing, and this is why we need
embeddings which respect arbitrary choices.

What has to be known of the global iteration? We need a system of bases, that is, complete Boolean
algebras of size less than κ, each of them with a regular cardinal as its length, with embeddings
from the shorter to the longer ones. And for every regular uncountable δ < κ and every cardinal t
between δ and κ with a certain property f there has to be a place for a run of length δ at t
(`AllowsRun`). This is a base whose length is larger than t and which is the completion of a partial
ordering R ∗ V as above. The bases of length less than t have to be seen by R, and for t < r the
whole partial ordering at t has to be a projection of the part before r. Finally, the cardinals have
to be suitable for a run of length δ, in the sense of `TerminalForcing.RunAt`. Two clauses of this
last definition are demanding. The base at t has absorbing extensions, for the length of every base
which is shorter than t. And all inverse limits over the base at t which might occur in a run are
good up to its length.

The upshot is the theorem `TerminalForcing.HasPlacesForRuns.exists_model`, with which this part of
the proof ends. Suppose that a system of bases has places for all runs at the cardinals with the
property f, that every inaccessible t which is closed under a certain function has this property,
and that there is a non-trivial admissible algebra over some base. Then there is a model of ZFC in
which no regular cardinal above ω₁ carries an Aronszajn tree. This is all that the other parts of
the proof have to know. For them the bases are the completions of the initial segments of one long
iteration, see Conclusion/IterationAndBridges, and most of the work goes into the two clauses just
mentioned.

## Main definitions

* `TerminalForcing.AllowsRun`: a place for a run.
* `TerminalForcing.AllowsRun.Linked`: a place at a larger cardinal comes after a place at a smaller
  one.
* `TerminalForcing.AllowsRun.data`: the data at a place, for a list of dense sets.
* `TerminalForcing.HasPlacesForRuns`: the hypothesis on the global iteration.

## Main results

* `OneStep.exists_masterCondition`, `OneStep.exists_agree_below`: the master condition, and the
  agreement of the two homomorphisms below some nonzero element.
* `TerminalForcing.AllowsRun.exists_comparison`: the product at t can be compared with the algebra
  X.
* `TerminalForcing.exists_place_with_steps`: for every list of dense sets there is a place with
  steps for all of them.
* `TerminalForcing.HasPlacesForRuns.exists_model`: a system with places for all runs gives the model
  which we want.
-/

@[expose] public section

open Cardinal Set Order TauCeti.Forcing
open scoped Classical
universe u
noncomputable section

namespace TreeProperty
open StageMaps

/-! ### The homomorphism which belongs to a projection

Let R be the part before the larger cardinal, and let W be the whole partial ordering at the smaller
one. A projection from R to W induces a complete homomorphism from the completion of W to the
completion of R ∗ U, and this is the way in which the system of bases connects the two cardinals.
-/

namespace OneStep
variable {W R Y B C : Type u} [Preorder W] [Preorder R] [CompleteBooleanAlgebra B]
    [CompleteBooleanAlgebra C] {U : Iterations.PosetName R Y}

/-- The complete homomorphism from the completion B of W to the completion C of R ∗ U which belongs
to the projection π from R to W. -/
def projected (π : Posets.Projection R W) (m : CompletionMap W B) (n : CompletionMap U.TwoStep C) :
    CompleteLatticeHom B C :=
  BV.inducedHom (U.fst.comp π) m n

/-- A condition v of R ∗ U forces the image of z if and only if the projection of its first
coordinate forces z. -/
theorem projected_below (π : Posets.Projection R W) (m : CompletionMap W B)
    (n : CompletionMap U.TwoStep C) (z : B) (v : U.TwoStep) :
    n v ≤ projected π m n z ↔ m (π v.1) ≤ z := BV.le_inducedHom_iff _ _ _ _ _

/-- Say that b lies above the root if and only if for some q in R all conditions (q,g) lie below b.
-/
def LiesAboveRoot (n : CompletionMap U.TwoStep C) (b : C) :=
  ∃ q : R, ∀ g : Y, n (q, g) ≤ b

end OneStep

/-! ### The master condition

Let W be the partial ordering at the smaller cardinal, let R be the part before the larger one, and
let U be the R-name for what happens there. The embedding acts on W by a map G from W to R ∗ U, and
there is a projection π from R to W. We look for a condition g of U such that (q,g) lies below G (π
q) for every q in R. The point is that W is small: it has fewer elements than the closure of U
allows. At q we have to go below the second coordinates of all G w with π q ≤ w. These conditions
are directed, because the one which belongs to w = π q lies below all others. So they have a lower
bound, and this is the g we want.

Consider now the join of all conditions (q,g) in the completion C of R ∗ U. There are two
homomorphisms from the completion of W to C, one given by the embedding and one given by the
projection. We show that they agree below this join.
-/

namespace OneStep
variable {R W Y B C : Type u} [Preorder R] [Preorder W] [CompleteBooleanAlgebra B]
    [CompleteBooleanAlgebra C] {η : Cardinal.{u}} {U : Iterations.PosetName R Y}
    {G : W → U.TwoStep} {m : CompletionMap W B} {n : CompletionMap U.TwoStep C}

/-- The master condition. Let W have fewer than η elements, let U be forced to be <η-directed
closed, let π and G be monotone, and let every r in R extend the first coordinate of G (π r). Then
there is one g such that (r,g) extends G (π r) for all r in R. -/
theorem exists_masterCondition {π : R → W} (small : #W < η) (tail : U.IsDirectedClosed η)
    (mono : Monotone π) (push : Monotone G) (below : ∀ r, r ≤ (G (π r)).1) :
    ∃ g : Y, ∀ r, U.condition r g ≤ G (π r) := by
  let A (w : W) (r : R) := π r ≤ w
  let f (w : W) := (G w).2
  have proj (r : R) (w : W) (h : A w r) : U.le r (f (π r)) (f w) := U.mono (below r) (push h).2
  obtain ⟨g, sel⟩ := tail W small f A (fun _ _ _ a b ↦ (mono a).trans b)
    (fun r i j a b ↦ ⟨r, le_rfl, π r, le_rfl, proj r i a, proj r j b⟩)
  exact ⟨g, fun r ↦ ⟨below r, sel _ _ le_rfl⟩⟩

/-- If f z lies below g z on c, for all z, then the homomorphisms f and g agree on c. -/
theorem agree_of_le {f g : BoundedLatticeHom B C} {c : C} (h : ∀ z, c ⊓ f z ≤ g z) (z : B) :
    c ⊓ g z = c ⊓ f z := by
  refine le_antisymm (le_inf inf_le_left ?_) (le_inf inf_le_left (h z))
  have a := h zᶜ
  rw [map_compl', map_compl', le_compl_iff_disjoint_right, disjoint_iff, inf_right_comm] at a
  exact disjoint_compl_right_iff.mp (disjoint_iff.mpr a)

/-- One master condition works for all candidates. The homomorphism `jump` must send a bound
for w to a bound for G w. Then it agrees with the projection map on an element c which
meets every support lying above a root. -/
theorem exists_agree_below {π : Posets.Projection R W} (small : #W < η)
    (tail : U.IsDirectedClosed η) (push : Monotone G) (below : ∀ r, r ≤ (G (π r)).1)
    {jump : BoundedLatticeHom B C}
    (compat : ∀ w z, m w ≤ z → n (G w) ≤ jump z) :
    ∃ c : C, (∀ b, LiesAboveRoot n b → c ⊓ b ≠ ⊥) ∧
      ∀ z, c ⊓ jump z = c ⊓ projected π m n z := by
  obtain ⟨g, master⟩ := exists_masterCondition small tail π.mono push below
  refine ⟨⨆ r : R, n (r, g), ?_,
    agree_of_le (f := (projected π m n).toBoundedLatticeHom) fun z ↦ ?_⟩
  · rintro b ⟨q, hq⟩
    exact ne_bot_of_le_ne_bot (n.ne_bot (q, g)) (le_inf (le_iSup (fun r ↦ n (r, g)) q) (hq g))
  rw [iSup_inf_eq]
  refine iSup_le fun r ↦ n.le_of_forall_le_imp_le fun p h ↦ n.le_of_forall_le_exists_le fun q l ↦ ?_
  -- It suffices to look at a condition q which lies below (r,g) and below the image of z in the
  -- completion. It has an extension t which also extends (r,g). This t lies below the image under G
  -- of its own projection, and the projection lies below z. So t lies below `jump z`.
  have a := (n.monotone' l).trans h
  obtain ⟨t, u, v⟩ := n.inf_ne_bot_iff.mp (n.inf_ne_bot_of_le (a.trans inf_le_left))
  have less : t ≤ G (π t.1) := (show t ≤ U.condition t.1 g from ⟨le_rfl, v.2⟩).trans (master _)
  exact ⟨t, u, (n.monotone' less).trans (compat _ _ ((projected_below π m n z t).mp
    ((n.monotone' u).trans (a.trans inf_le_right))))⟩

end OneStep

/-! ### Places for runs

A place for a run at the cardinal c is a base which is the completion of a partial ordering R ∗ V,
together with the cardinals of the run. Suppose that places p at c and q at r > c are given, where q
comes after p. For a list of dense sets we consider the candidates at both places. Then we have data
at c and at r in the sense of `OneStep.DataAt`, and we consider an embedding j from the data at c to
those at r. We compare the product at c with an algebra X of the run. Suppose that a candidate at r
extends X↾x. We evaluate the product at r at the coordinate which belongs to this candidate, to the
set s of all images of elements of the index set at c, and to the table which contains every element
of X with its code. So s plays the part of the seed, and the table shows that every element of X is
the value of some element of the product.
-/

namespace TerminalForcing
open InverseLimits StageSystem OneStep
variable {S : BaseSystem.{u}} {κ c δ r : Cardinal.{u}} {i : S.I}

/-- A cardinal c at which a run of length δ can take place. We need the data of a run, over a base
which is the completion of a partial ordering R ∗ V as in `PosetAt`. -/
structure AllowsRun (S : BaseSystem.{u}) (κ δ c : Cardinal.{u}) extends RunAt S c δ where
  /-- The partial ordering R ∗ V. -/
  place : PosetAt c
  width : #place.V.TwoStep < κ
  /-- The base at i is its completion. -/
  completion : CompletionMap place.V.TwoStep (S.B i)
  /-- Let a be a nonzero element of a base whose length is less than c. Then for some q in R all
  conditions (q,g) lie below the image of a. -/
  seen : ∀ j (h : S.length j < c) (a : S.B j), a ≠ ⊥ →
    LiesAboveRoot completion (S.toLonger (h.trans lt_length).le a)

namespace AllowsRun

/-- Say that q comes after p if and only if the length of q is at least that of p, the part of q
before the cardinal r projects to the whole partial ordering of p, as in `ProjectsToEarlier`, and
the embedding which belongs to the system of bases is the one which this projection induces. (The
two places may belong to runs of different lengths δ and δ'.) -/
def Linked {δ' : Cardinal.{u}} (p : AllowsRun S κ δ c) (q : AllowsRun S κ δ' r) :=
  ∃ (w : ProjectsToEarlier p.place q.place) (l : S.length p.i ≤ S.length q.i), ∀ a,
    S.toLonger l a = projected w.π p.completion q.completion a

variable (p : AllowsRun S κ δ c) (q : AllowsRun S κ δ r) (g : NumericalAssumptions S κ)
  (Δ : δ.ord.ToType → Set (Condition κ S)) (a : δ.ord.ToType)

/-- The data at c for all dense sets: the base at i, and for the a-th dense set the index set V a,
the product over the candidates, and the elements of this product which are labelled by the ordinals
below c. -/
@[reducible] def data : DataAt δ.ord.ToType c where
  place := p.place
  B := S.B p.i
  completion := p.completion
  H := p.V
  Y a := Candidate (Δ a) c δ
  arms a := p.arms a (Δ a)
  tags a z := (p.productStage a (Δ a)).tag (enumerateLabels (p.lt g).le z)

/-- All these data are smaller than κ. -/
theorem mk_data_lt : ∀ k, #((p.data g Δ).X k) < κ
  | .base => g.mk_base_lt _
  | .poset => p.width
  | .root => by
    obtain ⟨x, _⟩ := p.place.tail PEmpty (mk_eq_zero PEmpty ▸ p.inaccessible.pos) PEmpty.elim
      (fun _ _ ↦ False) (fun _ _ _ _ h ↦ h) fun _ i ↦ i.elim
    exact (mk_le_of_injective (f := fun w ↦ (w, x)) fun _ _ e ↦ congrArg Prod.fst e).trans_lt
      p.width
  | .points a => (p.mk_V_le a).trans_lt (p.mk_E_lt.trans (g.length_lt _))
  | .product a => by
    -- The product is centered over the base by at most #(V a) filters.
    obtain ⟨T, F, l, _⟩ := Arm.exists_centering (p.mk_V_inaccessible a).aleph0_lt.le
      (p.card_coordinate_le a (Δ a) g) (p.arms_isSmall a)
    exact F.card_lt g.inaccessible (g.mk_base_lt _)
      ((l.trans (p.mk_V_le a)).trans_lt (p.mk_E_lt.trans (g.length_lt _)))

variable {p q}

open scoped BV.ConeAlgebra in
/-- Suppose that a candidate y at r extends the algebra X at c below x. Then the product at c can be
compared with X below x. -/
theorem exists_comparison (j : TypeEmbedding c r (p.data g Δ).X (q.data g Δ).X)
    (h : ∀ k, j.map ((p.data g Δ).val k) = (q.data g Δ).val k) (small : #p.place.V.TwoStep < r)
    (link : p.Linked q) {X : LabelledStage (labelsBelow κ c) (S.B p.i)} {x : X.C}
    {y : Candidate (Δ a) r δ} (e : Extension (below X x) y.1.alg)
    {code : X.C → p.V a → S.B p.i} (areCodes : AreCodes X.K code) :
    Nonempty (Comparison c X.K (Arm.base (p.arms a (Δ a)) (p.V a))
      (Arm.atTag (p.arms a (Δ a)) (p.V a))
      (Sum.elim (Arm.answer (p.arms a (Δ a)) (p.V a) ∘ code) ((p.data g Δ).tags a))
      (Sum.elim id fun i ↦ X.tag (enumerateLabels (p.lt g).le i)) (S.length p.i) x) := by
  obtain ⟨w, l, base⟩ := link
  let f := e.comp (.toBelow x)
  have fx : f.hom x = ⊤ := (congrArg e.hom (Extension.toBelow_eq_top x)).trans (map_top _)
  let m := q.amalgam a y.2.isSmall
  -- Choose the condition before using the support of y.
  obtain ⟨c', meets, eq⟩ := exists_agree_below small q.place.tail (DataAt.push_mono j h)
    (DataAt.le_push j h w) (fun _ _ ↦ DataAt.push_le_jump j h)
  have pos := meets _ (q.seen y.1.i y.2.isSmall.length_lt (projection y.1.alg.K ⊤)
    (projection_ne_bot _ top_ne_bot))
  let d := m.L c'
  have al (u) : d ⊓ m.L (DataAt.jump j h u) = d ⊓ m.L (S.toLonger l u) := by
    rw [base]
    exact ((map_inf m.L _ _).symm.trans (congrArg m.L (eq u))).trans (map_inf m.L _ _)
  -- We take the coordinate at which s consists of the images of all elements of V a, and at which
  -- the table contains every element of X with its code.
  let i : p.V a → q.V a := j.map (σ := .base (.points a))
  let t := Equiv.ofInjective i j.injective
  let s : (q.arms a (Δ a) y).Sheet (q.V a) :=
    ⟨range i, mk_range_le.trans (((p.mk_V_le a).trans p.mk_E_lt.le).trans f.length_le),
      range fun x ↦ (f.hom x, fun h ↦ S.toLonger f.length_le (code x (t.symm h)))⟩
  -- We pass to the relative algebra below d. There the two homomorphisms from the base agree.
  let out : CompleteLatticeHom m.D ↥(Iic d) := BV.ConeAlgebra.restrict d
  have live : Nontrivial (↥(Iic d)) :=
    ⟨⊤, ⊥, fun z ↦ ne_bot_of_le_ne_bot (m.live _ inf_le_right pos)
      (OrderHomClass.mono m.L inf_le_left) (congrArg Subtype.val z)⟩
  let left := (out.comp m.J).comp f.hom
  let right := out.toBoundedLatticeHom.comp
    ((Arm.atCoordinate (A := q.arms a (Δ a)) ⟨y, s⟩).toBoundedLatticeHom.comp (DataAt.carry j h a))
  have cols (u) : out (m.L (S.toLonger _ (S.toLonger f.length_le u))) = left (X.K u) :=
    (congrArg out (m.commute _)).trans (congrArg (fun v ↦ out (m.J v)) (f.map_base u).symm)
  have sq (u) : out (m.L (DataAt.jump j h u)) = left (X.K u) := by
    rw [← cols, S.toLonger_comp]
    exact Subtype.ext (al u)
  have rows (x b) :
      out (m.L (j.map (σ := .fn (.base (.points a)) (.base .base)) (code x) (t b).val)) =
        left (X.K (code x b)) :=
    (congrArg (fun v ↦ out (m.L v))
      (j.map_app (σ := .base (.points a)) (τ := .base .base) (code x) b).symm).trans (sq _)
  refine ⟨↥(Iic d), left, right, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (congrArg (fun v ↦ out (m.J v)) fx).trans
      ((congrArg out (map_top m.J)).trans (map_top out))
  · exact ((addsNoSubsets_of_surjective (BV.ConeAlgebra.onto d)).comp
      (m.reads.of_card_le ((mk_ord_toType _).trans_le f.length_le))).comp f.reads
  · intro U few F
    exact (congrArg out ((congrFun (DataAt.carry_preservesSmallJoins j h a U few F) ⟨y, s⟩).trans
      iSup_apply)).trans (map_iSup out _)
  · intro u
    change out (DataAt.carry j h a (Arm.base (p.arms a (Δ a)) (p.V a) u) ⟨y, s⟩) = _
    rw [DataAt.carry_base]
    exact sq u
  · rintro (x' | b)
    · change out (DataAt.carry j h a (Arm.answer (p.arms a (Δ a)) (p.V a) (code x')) ⟨y, s⟩) = _
      rw [DataAt.carry_answer]
      exact decode_code (a := q.arms a (Δ a) y) (s := s) t (up := S.toLonger f.length_le)
        (own := f.hom) areCodes rows cols (fun _ ↦ rfl) rfl x'
    · change out (DataAt.carry j h a ((p.data g Δ).tags a b) ⟨y, s⟩) = out (m.J (f.hom _))
      rw [DataAt.carry_tags]
      obtain ⟨mem, tag⟩ := f.map_tag (enumerateLabels (p.lt g).le b)
      have same := enumerateLabels_agree (f := (q.lt g).le) (e := (p.lt g).le) (j.map_ordinal b)
      refine (congrArg out ((q.stage_tag a y.2.isSmall (same ▸ mem)).trans ?_)).trans
        (congrArg (fun v ↦ out (m.J v)) tag.symm)
      exact congrArg (fun s ↦ m.J (y.1.alg.tag s)) (Subtype.ext same)
  · intro G
    change out (DataAt.carry j h a (Arm.gather (p.arms a (Δ a)) (p.V a) G) ⟨y, s⟩) =
      ⨆ b, out (DataAt.carry j h a (G b) ⟨y, s⟩)
    exact (congrArg out (DataAt.carry_gather j h a G s rfl)).trans (map_iSup out _)

/-- Under the same assumptions let r be as in `RunAt.HasExtensionsBelow` for the a-th dense set.
Then there are steps at c which take care of this dense set. -/
theorem hasSteps (j : TypeEmbedding c r (p.data g Δ).X (q.data g Δ).X)
    (h : ∀ k, j.map ((p.data g Δ).val k) = (q.data g Δ).val k) (small : #p.place.V.TwoStep < r)
    (link : p.Linked q) (able : p.HasExtensionsBelow a (Δ a) r) : p.HasSteps a (Δ a) := by
  intro X hX
  have few := p.card_coordinate_le a (Δ a) g
  have inf := (p.mk_V_inaccessible a).aleph0_lt.le
  have _ := hX.nontrivial
  obtain ⟨F, on, short, norm, base, tag⟩ := OneStep.exists_step inf few (p.arms_isSmall a)
    (fun T l ↦ p.few_subsets T (l.trans (p.mk_V_le a))) hX.few fun code areCodes x n ↦ by
      -- By the choice of r some candidate at r extends X below x.
      obtain ⟨y, ⟨f⟩⟩ := able.exists_candidate hX n
      exact exists_comparison g Δ a j h small link f areCodes
  have _ : Nontrivial (Arm.Product (p.arms a (Δ a)) (p.V a)) := nontrivial_of_hom F
  have fine (y : Candidate (Δ a) c δ) := p.stage_isStageFor a y.2.isSmall y.2.le_length y.2.regular
  refine ⟨p.productStage a (Δ a), F, Arm.isStageFor inf few (p.arms_isSmall a)
    (fun y ↦ (fine y).good) fun y ↦ (fine y).regular,
      Arm.isLegalStep (p.lt_mk_V a).le inf few (p.arms_isSmall a) norm,
      p.takesCareOf_product a _, on, short, base, fun s ↦ ?_⟩
  obtain ⟨u, rfl⟩ := (enumerateLabels (p.lt g).le).surjective s
  exact tag u

end AllowsRun

/-! ### The choice of the embedding

So far the embedding was given. Now let κ be a Vopěnka cardinal, and let a list of δ dense sets be
given. Suppose that there are places for runs of length δ at all cardinals t between δ and κ which
have the property f. At each of them we have the candidates and a bound u(t) < κ for the extensions
which are needed at t. All this is chosen before the embedding. Then Vopěnka's principle gives
cardinals t < r with an embedding from the data at t to those at r, where r > u(t). By the last
section there are steps at t for all dense sets of the list, and this is what we want.
-/

/-- The possible places of a run: cardinals between δ and κ with the property f. -/
abbrev Focus (κ δ : Cardinal.{u}) (f : Cardinal.{u} → Prop) :=
  {t : Cardinal.{u} // δ < t ∧ t < κ ∧ f t}

variable {f : Cardinal.{u} → Prop} {b : Cardinal.{u}} {Δ : δ.ord.ToType → Set (Condition κ S)}

/-- Let κ be a Vopěnka cardinal, let κ and the system satisfy the numerical assumptions, and let f
be a property which holds at closure points. Let δ < κ. Suppose that at each cardinal t with δ < t <
κ and the property f a run of length δ can take place, and that the places at larger cardinals come
after the places at smaller ones. Then for any δ dense sets and any b < κ there is such a cardinal t
> b with steps for all these dense sets. -/
theorem exists_place_with_steps (g : NumericalAssumptions S κ) (v : NoAronszajn.IsVopenka κ)
    (w : HoldsAtClosurePoints κ f) (low : δ < κ) (l : b < κ)
    (Z : ∀ t : Focus κ δ f, AllowsRun S κ δ t.val)
    (coh : ∀ t r : Focus κ δ f, t.val < r.val → (Z t).Linked (Z r))
    (dense : ∀ a p, ∃ q ≤ p, q ∈ Δ a) :
    ∃ t : Focus κ δ f, b < t.val ∧ ∀ a, (Z t).HasSteps a (Δ a) := by
  obtain ⟨F, hF, cl⟩ := w
  have inf := g.inaccessible.aleph0_lt
  have few : #δ.ord.ToType < κ := (mk_ord_toType _).trans_lt low
  -- The order of the choices matters. For every t we have the data at t, which contain the
  -- candidates for all dense sets, and a bound u t < κ for the extensions.
  choose u small useAt using fun t ↦ (Z t).exists_bound g dense
  let G (x : Cardinal.{u}) : Cardinal.{u} := max (F x)
    (if h : δ < x ∧ x < κ ∧ f x then max (u ⟨x, h⟩) #(Z ⟨x, h⟩).place.V.TwoStep else 0)
  -- Only now do we take an embedding.
  obtain ⟨t, r, ht, hr, bt, tr, -, -, clr, j, h⟩ := exists_typeEmbedding v
    (E := fun t ↦ δ < t ∧ t < κ ∧ f t)
    ⟨StepBase δ.ord.ToType, fun t h ↦ ((Z ⟨t, h⟩).data g Δ).X, StepConstant δ.ord.ToType,
      StepConstant.type, fun t h ↦ ((Z ⟨t, h⟩).data g Δ).val⟩
    (StepBase.mk_lt inf few) (StepConstant.mk_lt inf few)
    (fun t h i _ ↦ (Z ⟨t, h⟩).mk_data_lt g Δ i) (F := G)
    (fun x hx ↦ by
      refine max_lt (hF x hx) ?_
      split
      · exact max_lt (small _) (Z _).width
      · exact inf.pos) (max_lt low l)
    fun t h k big c ↦ ⟨(le_max_left _ _).trans_lt h, k, cl t k big fun x hx ↦
      (le_max_left _ _).trans_lt (c x hx)⟩
  have lt := (le_max_right _ _).trans_lt (clr t tr)
  rw [dite_eq_left ht] at lt
  exact ⟨⟨t, ht⟩, (le_max_right _ _).trans_lt bt, fun a ↦ AllowsRun.hasSteps g Δ a j h
    ((le_max_right _ _).trans_lt lt) (coh ⟨t, ht⟩ ⟨r, hr⟩ tr)
    ((useAt ⟨t, ht⟩ a).mono ((le_max_left _ _).trans_lt lt).le)⟩

variable {δ₁ δ₂ t₁ t₂ : Cardinal.{u}}

/-- The same place, for cardinals which are equal to δ and c. -/
def AllowsRun.move (p : AllowsRun S κ δ c) (h : δ = δ₁) (h' : c = t₁) : AllowsRun S κ δ₁ t₁ :=
  h ▸ h' ▸ p

/-- If one place comes after another one, then this remains true when we replace the cardinals by
equal ones. -/
theorem AllowsRun.Linked.move {p : AllowsRun S κ δ c} {q : AllowsRun S κ δ₁ r} (l : p.Linked q)
    (h : δ = δ₂) (h' : c = t₁) (k : δ₁ = δ₂) (k' : r = t₂) :
    (p.move h h').Linked (q.move k k') := by
  subst h h' k k'
  exact l

/-- Say that the system has places for all runs if and only if for every regular uncountable δ < κ a
run of length δ can take place at each cardinal t with the property f and δ < t < κ, where the
places at larger cardinals come after the places at smaller ones. -/
def HasPlacesForRuns (S : BaseSystem.{u}) (κ : Cardinal.{u}) (f : Cardinal.{u} → Prop) :=
  ∀ δ : Cardinal.{u}, ℵ₀ < δ → δ.IsRegular → δ < κ →
    ∃ Z : ∀ t : Focus κ δ f, AllowsRun S κ δ t.val,
      ∀ t r : Focus κ δ f, t.val < r.val → (Z t).Linked (Z r)

/-- Let κ be a Vopěnka cardinal, and let κ and the system satisfy the numerical assumptions. Suppose
that the system has places for all runs at the cardinals with the property f, that this property
holds at closure points, and that there is a non-trivial admissible algebra over some base. Then
there is a countable well-founded model of ZFC in which no regular cardinal above ω₁ carries an
Aronszajn tree. -/
theorem HasPlacesForRuns.exists_model (a : HasPlacesForRuns S κ f) (g : NumericalAssumptions S κ)
    (v : NoAronszajn.IsVopenka κ) (w : HoldsAtClosurePoints κ f) {C : Type u}
    [CompleteBooleanAlgebra C] [Nontrivial C] {K : CompleteLatticeHom (S.B i) C}
    (k : IsAdmissible (S.length i) K) :
    ∃ (M : Type) (E : M → M → Prop), Countable M ∧ WellFounded E ∧
      NoAronszajn.ZFC E ∧ NoAronszajn.NoAronszajnTreesAboveOmega1 E := by
  refine HasRuns.exists_model g (fun d hi reg l b low Δ dense ↦ ?_) k
  obtain ⟨Z, h⟩ := a d hi reg l
  obtain ⟨t, m, k⟩ := exists_place_with_steps g v w l low Z h dense
  exact ⟨t.val, m, (Z t).toRunAt, k⟩

end TerminalForcing

end TreeProperty
