# The tree property at every regular cardinal above $\omega_1$

## 1. The theorem

A $\kappa$-tree is a partial ordering in which the predecessors of each point are well-ordered,
the height is $\kappa$, and each level is nonempty and of cardinality less than $\kappa$.
A branch is cofinal if it meets every level. We say that $\kappa$ has the **tree property** if
every $\kappa$-tree has a cofinal branch.

**Theorem.** *Suppose that $T$ is a Vopěnka cardinal. There is a countable transitive model
of ZFC in which every regular cardinal greater than $\omega_1$ has the tree property.*

Here and below all the cardinals occurring in the conclusion are cardinals of the same model.
The distinction matters even at the bottom of the interval. Below the first condition which we
construct, the ground model's $\omega_1$ is countable.

There are two difficulties with the assertion. The first occurs already on a short interval.
If $\mu$ is infinite and $2^\mu=\mu^+$, a theorem of Specker gives a $\mu^{++}$-Aronszajn tree.
Thus in the desired model $2^\mu>\mu^+$ for **every** infinite $\mu$. This applies, in particular,
when $\mu$ is a singular strong limit. The second difficulty concerns the upper end of the
construction. We would like to stop at $T$ and take a model of height $T$. What ensures that the
forcing which deals with all the cardinals below $T$ leaves $T$ regular?

The answer to the second question dictates the form of the forcing. Its conditions are complete
Boolean algebras. We shall be able to decide a family of fewer than $T$ dense sets in a single
such algebra. The argument for this assertion occupies [§3](#3-the-terminal-forcing).
[Sections 4–7](#4-the-successor-of-a-regular-cardinal) give the construction of the algebras.

This is an account of the proof. We use the language of generic extensions when convenient.
The formal argument uses names, Boolean values and density. The [dictionary](#9-dictionary)
locates the definitions and proofs, including the hypotheses of the intermediate lemmas.
The observation concerning Specker's theorem is motivation, external to the formal argument.

### Two consequences of the hypothesis

Fix an inaccessible $T$ satisfying the following principle. Given a language of cardinality
less than $T$ and a sequence $\langle\mathcal A_i:i<T\rangle$ of structures for this language,
each of cardinality less than $T$, there are distinct $i,j$ and an elementary embedding of
$\mathcal A_i$ into $\mathcal A_j$.

**Fact 1.1.** *There are arbitrarily large inaccessible $d<T$ such that for every $I$ of
cardinality less than $T$ there is a normal fine $d$-complete ultrafilter on
$\mathcal P_d(I)$.*

As usual, $\mathcal P_d(I)$ is the set of subsets of $I$ of cardinality less than $d$.
One also obtains a Menas function at each of the cardinals chosen for the construction. Its
use is to bound the size of a forcing available at a stage of a preparation.

For the second consequence fix a set of eligible cardinals below $T$ containing all sufficiently
large inaccessible closure points of a given function. At each eligible $t$ prescribe sets $X_i(t)$
of size less than $T$, with fewer than $T$ indices. Form types from these sets and the ordinals
below $t$ by taking power sets and function spaces. Prescribe fewer than $T$ constants in these
types, in the same signature at each $t$. Operations on an algebra, for example, can be constants.

**Fact 1.2.** *Given $b<T$ and a function $f$ on the cardinals below $T$ with values below $T$,
one can find eligible $t,r$ with*

$$
 b<t<r<T,\qquad f(t)<r,
$$

*where $t$ is inaccessible, and maps $j$ from the types at $t$ to the corresponding types at
$r$ preserving the specified constants, membership and evaluation. The maps fix the ordinals
below $t$.*

One includes $f$ in the closure requirement on $r$. The essential point is that the data at
$t$ may depend on $t$ in an arbitrary manner. In §3 they will depend on the dense sets that
have been given to us. There is no elementarity assumption on those dense sets.
For the maps of simple types we use only the preservation just stated. A further operation
that must be respected is explicitly included among the constants.

## 2. The Boolean formulation

Let $C$ be a complete Boolean algebra. If $d$ is a regular cardinal of the ground model,
say that $C$ is **good at $d$** if the disjunction of the following three statements has
Boolean value one.

1. Every ordinal less than $d$ is countable.
2. For some ground model cardinal $a<d$ there is a partial map from $a$ cofinal in $d$.
3. For some ground model cardinal $a<d$ each ordinal less than $d$ is the range of a
   partial map on $a$, and every tree of height $d$ with levels of cardinality at most $a$
   has a cofinal branch.

The assertion is local. Both the alternative and the witness $a$ may depend on the condition.
Say that $C$ is good **through** $\lambda$ if it is good at every ground model regular
$d\leq\lambda$. The same terminology applies to a forcing by way of its completion.

Suppose that $d$ is regular and greater than $\omega_1$ in the extension. Neither of the first
two alternatives is possible. In the third, every level of size less than $d$ has size at most
$|a|$ in the extension. Thus the trees in question have branches. Moreover an ordinal that was
singular or failed to be a cardinal in the ground model cannot become a regular cardinal. This
explains the restriction to ground model regular cardinals.

An extension of $C$ is given by a complete homomorphism $h:C\longrightarrow C'$. We allow
a kernel. In particular, $x\mapsto x\wedge p$ gives the relative algebra $C\mathbin{\upharpoonright}p$.
We say that the extension adds no subsets of $a$ if for each sequence of $a$ elements of $C'$,
densely below one the sequence agrees with the image under $h$ of a sequence from $C$.
Agreement below $q$ means agreement after meeting each term with $q$.

**Lemma 2.1.** *Suppose that $a$ is infinite, $C$ is good through $a$, and the extension
$C'$ adds no subsets of $a$. Then $C'$ is good through $a$.*

Indeed the names for the functions, orders and branches in the definition can be given by
matrices of at most $a$ Boolean values. On a dense set these matrices lift to the old algebra.
The proof with matrices also gives the version needed at inverse limits. A surjective Boolean homomorphism preserving
joins of length less than an uncountable $\lambda$ carries the value of goodness at $d<\lambda$
to the corresponding value in its range.

**Theorem 2.2.** *Let $C$ be a nontrivial complete Boolean algebra. Suppose that*

1. *in the Boolean extension each ground model set of size less than $T$ has fewer than $T$ subsets,*
2. *$C$ is good at every regular $d<T$, and*
3. *$C$ preserves the regularity of $T$.*

*Then there is a model as in the theorem of §1.*

The first and third assertions give the bounds for the rank construction at $T$. In particular
a set of fewer than $T$ arguments cannot require an unbounded set of ranks for its values.
The second assertion gives the tree property throughout the required interval.

A qualification about rank is essential. Call a name $x$ **small** if each child is small
and

$$
 \bigvee_{\operatorname{rank}(y)<T}\Vert x=y\Vert=1.
$$

Small names are closed under mixing along maximal antichains. Closure under mixing can fail for the
names of external rank less than $T$. In fact on an antichain of size $T$ one can mix the names of all
the ordinals below $T$. For an ultrafilter avoiding the joins of bounded initial segments of
this antichain, the resulting ordinal exceeds every one of the canonical ordinals below $T$.

For an ultrafilter $U$ on $C$ identify small names $x,y$ when $\Vert x=y\Vert\in U$ and
interpret membership in the same manner. The preceding example explains why one cannot
first take the quotient and then choose an externally bounded representative in every
equivalence class. Nor can one infer from $\bigvee_i b_i\in U$ that some $b_i$ belongs to $U$.

Here is the rule that replaces that inference. Suppose a property of ultrafilters has a
Boolean value $b$. If the property holds for every ultrafilter containing $b_i$, for each
$i$, then $b_i\leq b$ for each $i$. Hence $\bigvee_i b_i\leq b$. By mixing, an existential
quantifier has a witness attaining its value. Induction now gives a Boolean value for every
first-order formula with fixed small names as parameters. This suffices for the rule, in
particular for the two axiom schemes. Local bounds on the ranks of the possible values
give a set containing the range in Replacement. Separation and uniqueness give the range
itself.

The full quotient may be ill-founded. We can, however, arrange that a countable
elementary substructure is well founded. First form the closed Skolem terms and
choose names for their values by the mixing argument. This can be done before
choosing any ultrafilter. The image of the terms in any quotient contains
witnesses for existential formulas with parameters in that image.

Enumerate the terms. At the turn of a name $x$ let $b$ be the current condition.
Choose a small name $x^*$ of least external rank for which $q_x=b\wedge\Vert x=x^*\Vert>0$
and continue below $q_x$. The name $x$ itself was available. No stronger condition
can identify $x$ with a name of smaller rank. Let $U$ be an ultrafilter containing
the descending sequence.

If $[x]\in[y]$, then $q_x\wedge\Vert x\in y^*\Vert>0$. Thus for some child $z$ of
$y^*$ we have $q_x\wedge\Vert x=z\Vert>0$. The rank of $x^*$ is at most that
of $z$, which is strictly less than the rank of $y^*$. Choose a term for each
class. The ranks of the corresponding representatives decrease along membership.
The elementary substructure is therefore well founded in the ground universe.
Its Mostowski collapse gives the required countable transitive set.

## 3. The terminal forcing

### Conditions

Let $\langle B_i:i\in I\rangle$ be a system of complete Boolean algebras with distinct
regular uncountable lengths $a_i<T$ and coherent maps from shorter to longer bases.
The bases will be the completions of initial segments of an iteration. We first describe
the forcing $\mathbb P$ obtained from them.

Write a condition as $p=(E,a)$, suppressing the map from the base $B_i$ of length $a$ and
the labels on $E$. We require the following.

* $E$ is nontrivial, complete and of cardinality less than $T$. It preserves the regularity
  of $a$ and is good through $a$.
* Over $B_i$ the algebra $E$ is centered by fewer than $a$ filters, and the quotient has
  a dense subset of cardinality at most $a$.

The second clause has a useful algebraic form. A dense set for the quotient is a set $S$
such that the nonzero elements of the form $h(b)\wedge s$, for $b\in B_i$ and $s\in S$,
are dense in $E$. Centering is expressed by $B_i$-values for membership in filters which
cover the positive part of the quotient.

A stronger condition $(E',a')$ has $a'\geq a$ and a complete homomorphism from $E$ to $E'$
commuting with the maps from the bases and adding no subsets of $a$. A set of ordinals below
$T$ labels the elements of $E$ surjectively. Respect for the labels makes the witnessing
homomorphism unique. The labels bound the
number of conditions of bounded size and bounded labels. Restriction to a nonzero element
of $E$ is an extension of the same length.

### Deciding dense sets

For a set $D$ of conditions say that $q=(E,a)$ **decides** $D$ if for every $x\in E^+$
there are $0<y\leq x$ and $p\in D$ such that the relative algebra
$E\mathbin{\upharpoonright}y$, with the induced data, extends $p$.

**Theorem 3.1.** *For the bases constructed below, suppose that $p\in\mathbb P$, $b<T$ and
$\langle D_x:x\in X\rangle$ is a family of dense sets with $|X|<T$. There is a $q\leq p$
of length at least $b$ which decides every $D_x$.*

It would be considerably stronger to require a common extension in all the dense open sets.
The distinction is just what is needed in the following argument.

**Theorem 3.2.** *The regular completion of $\mathbb P$ satisfies the three requirements of
Theorem 2.2.*

**Proof.** Let $\dot f$ be a name for a function from $X$ to $T$, where $|X|<T$. For each
$x$ take the dense set which decides $\dot f(x)$. Apply Theorem 3.1 and let $E$ be the algebra
of the resulting condition. For a fixed $x$ there are at most $|E|$ choices for the value,
one for each of the relevant restrictions of $E$. The set of possible values for all $x$ has
size at most $|X|\cdot|E|<T$ and hence is bounded in $T$.

Now fix a condition of length $a\geq|X|$ and consider a name for a subset of $X$. The same
argument applied to membership gives, densely, a name over the algebra of a stronger condition.
The stronger algebra adds no subsets of $a$ over the given one. Consequently the original
algebra already supplies names for all the subsets of $X$ below that condition. There are fewer
than $T$ such names, by the strong limit property. Finally, conditions of length at least $d$
are dense for every $d<T$. Lemma 2.1 at these conditions proves the remaining assertion. $\square$

### Proof of Theorem 3.1

First suppose the list is nonempty and shorter than the length $\delta$ of $p$.
Repeat each set cofinally often in a list
$\langle D_\alpha:\alpha<\delta\rangle$. The base used in the construction has the form
$B(t)$, where $t$ is eligible, lies above the data of $p$, and is less than the length
$\xi$ of the base. We can require $t>b$. Once this case is proved, apply it first to the
single dense set $\mathbb P$, asking that the new length exceed both $b$ and the size of
the given family. For an empty family this suffices. Otherwise apply the same case again
at the new length.

Over this one base form an inverse system

$$
 X_0\longleftarrow X_1\longleftarrow \cdots
 \longleftarrow X_\alpha\longleftarrow X_{\alpha+1}\longleftarrow\cdots
 \qquad(\alpha<\delta).
$$

The first algebra extends $p$. Each successor algebra decides the corresponding dense set by
restriction. The backward homomorphism is the identity on the base and preserves joins of
length less than $t$. It satisfies a normality condition relative to a set $H_\alpha$ of
cardinality greater than $t$. The homomorphism plays the role of a measure with values in
$X_\alpha$. Completeness here concerns families in the ground model. At limits take the algebra
of coherent threads. Restrict the final limit to a nonzero part which extends $p$.
Cofinal repetition makes the restrictions deciding each dense set dense there.

**The successor step.** Fix $\alpha$ and put $X=X_\alpha$. We must obtain a map into $X$
from an algebra which decides $D_\alpha$. First construct a product $Y(t,\alpha)$ which
does not depend on the choice of $X$.

Call an extension $A$ of the base **absorbing** from $a$ to $\xi$ if every extension of
$A$ which is centered by fewer than $a$ filters, has quotient density at most $a$ and is
good through $a$, is good through $\xi$. For a candidate $y=(E_y,a_y)$ from $D_\alpha$
with data below $t$, use an absorbing algebra $A$ from $a_y$ to $\xi$. Here the map from
$B(t)$ to $A$ must be **injective**. It adds no subsets of $a_y$, and its quotient has a
dense subset of size at most $|H_\alpha|$. The injectivity ensures that the support of $y$
survives in the amalgam of $E_y$ and $A$ over the base of $y$. The amalgam adds no subsets
of $a_y$ over $E_y$. The amalgam is small over $A$
in the preceding sense. Lemma 2.1 and absorption therefore give goodness through $\xi$.
Candidates also satisfy $a_y\geq\delta$ and preserve the regularity of $\delta$.

Take the Boolean product of the amalgams for all the candidates. Factors are repeated with
a small subset of $H_\alpha$ and auxiliary data specifying a table. In the product a dense set
of restrictions chooses a factor and hence a member of $D_\alpha$.

**The order of the choices.** For each possible $t$ make all the products $Y(t,\alpha)$.
Consider the algebras $X$ allowed at a stage over $B(t)$. Given a positive $x\in X$, a
labelled copy of $X\mathbin{\upharpoonright}x$ is itself a condition of length $\xi$. By
density some $y\in D_\alpha$ extends it. The size and labelling bounds leave fewer than $T$
cases to consider at $t$. Regularity gives a single bound $f(t)<T$ on the data required for
these choices, for all $\alpha<\delta$.

Apply Fact 1.2 **after** the products and the bounds have been chosen. Include the operations
and tables among the prescribed constants. We obtain $t<r$ with $f(t)<r$ and maps taking
the product data at $t$ to the product data at $r$. In particular, the extension $y$ chosen
above is available as a candidate on the $r$ side. This is the only point at which we must
accommodate arbitrary dense subsets of the terminal forcing.

In the larger product use the factor given by this $y$, the set $j\mathbin{''}H_\alpha$ and
the corresponding table. Evaluation at the factor maps $Y(t,\alpha)$ into a common
algebra with $X$. After reconciling the two maps from the base, use the no-new-subsets
condition there. On a nonzero piece one can read the images of elements of $Y(t,\alpha)$
as elements of $X$. Their values are unique on the projection of this piece to $X$.
Such projections are dense, so the local definitions combine along a maximal antichain
of $X$. No common extension of the different choices of $y$ is needed.

For surjectivity, centering gives each $x\in X$ a code in $B(t)^{H_\alpha}$. Use a table
containing these codes together with the images of the corresponding elements of $X$.
The element of the smaller product answering the code of $x$ then maps to $x$.

**The master condition.** There are two maps from $B(t)$ to $B(r)$, the map just obtained
and the map of the system of bases. We need agreement on a nonzero part of the support
of the chosen candidate. Present the base at $t$ as the completion of $R(t)*\dot Q(t)$, where conditions of $R(t)$ are coded by bounded subsets of
$t$. The root codes are coherent under restriction, so that transport by $j$ agrees on
the earlier root with the specified projection. The first factor at $r$ projects onto
the entire iteration at $t$, inducing the given base map. It therefore supplies a filter
on that iteration. The images of its second coordinates form
a directed family of size less than $r$ in $\dot Q(r)$. Directed closure gives one common
extension $g$. The join of all $(u,g)$, for $u\in R(r)$, meets every positive root
support. The two maps agree below this join, so the same choice works for every
candidate. No lifting through $X$ is required.

**Limits.** For a limit segment put $\nu=\sup_\alpha |H_\alpha|$, taking the supremum over
that segment. Below $t$, the completeness of the backward maps transfers goodness. The step conditions
give a cofinal map from the index set into $t$ and a partial surjection from $t$ onto $\nu$.
For the latter, lift each row of a trace matrix. At a successor cut the preimages down by
the trace and remove overlaps. The diagonal union identity keeps their images unchanged.
At a limit all the pairwise meets are zero at every coordinate, which suffices.
Above $\nu$ the limit is centered over the base by at most $\nu$ filters. Thus the remaining
requirements concern the behavior at $\nu^+$ and the heights above it in centered
extensions of the base.
The next sections establish precisely these requirements, the absorbing extensions, and the
factorization used for the master condition. The formal hypotheses on the bases are collected
in [Places for runs](../NoAronszajn/TerminalForcing/PlacesForRuns.lean).

## 4. The successor of a regular cardinal

Fix regular cardinals $\beta<\tau<\xi$, with $\xi$ as in Fact 1.1. Let $P$ have cardinality
less than $\xi$. In the notation $M(\beta,\tau,\xi)$ the dependence on $P$ is suppressed.
A condition has two coordinates.

* The first is a partial function on $\xi$ of size less than $\beta$ whose values are names
  for elements of $2$. This is the Cohen part.
* For $\alpha<\xi$ the second coordinate gives approximations to a map from $\tau$ onto
  $\alpha$, using names over $P$ and the Cohen part below $\alpha$. Fewer than $\tau$ values
  are specified altogether. A dummy value permits the empty range.

In applications the Cohen names may be taken over a projection of $P$. Both coordinates have
two orderings. In one, equality of an old value with a new value is forced. In the other,
the old name itself is retained. If an extension in the first ordering is given, replace
the values on the old domain by the old names. This gives an equivalent extension in the
second ordering below the condition forcing agreement. Thus the product using literal
extension projects to the iteration. Literal extension gives closure by unions and the
Knaster property at $\xi$ by a $\Delta$-system argument.

Two provisos are important.

* The size bound on $P$ alone does not suffice for the tree property. For instance the
  forcing of finite sequences in $\tau$ has size $\tau$ and makes $\tau$ countable.
  Collapsing the intervening cardinals while preserving $\xi$ would then give
  $\xi=\omega_1$. The proof uses the factorization hypotheses called
  [`Levels`](../NoAronszajn/PreparedCardinals/FewAnswers.lean#L157) and
  [`BaseAt`](../NoAronszajn/PreparedCardinals/LiftedEmbedding.lean#L399).
  Among other things they imply that the earlier forcing preserves the regularity of $\tau$.
* Literal closure and a uniform lower bound for a family of requests depending on a generic
  filter are different assertions. At the collapse coordinate for $\alpha$, a name sees only
  the earlier Cohen bits. The bit at $\alpha$ can request one of two incompatible values at
  that coordinate. A single name using only the earlier bits cannot satisfy both requests in
  their respective cases. The proof uses lower bounds relative to the part of the forcing
  visible to the names.

For an embedding with critical point $\xi$, the image of the forcing has additional Cohen
coordinates and additional collapse coordinates indexed in $[\xi,j(\xi))$. Over the old Cohen
part the residual collapse is directed closed for families of size less than $\tau$. A node
on level $\xi$ of the image of a tree gives a branch through the old tree in a further
extension. We shall need a form of the branch argument which takes account both of this
extension and of the two orderings just described.

### Systems and coherent choices

Suppose that $A$ is centered over $B$ by filters $F_i$, $i\in I$, where $|I|<\tau$.
An $A$-name for a tree of height $\xi$ and width at most $\tau$ determines in the
$B$-extension a system of relations. Put $x\,R_i\,y$ if the Boolean value of the assertion
that $x$ precedes $y$ in the tree belongs to $F_i$. Each relation is tree-like.
For each node and each lower level there is a predecessor on that level for some relation.

The first principle, the tree property for systems at $(\tau,\xi)$, gives a cofinal set of
nodes any two of which have a common upper node for one fixed relation. For the second
principle consider tree-like relations $R_i$ on
ordinals below $\xi$. **Coherent choices** supply sets $G_\alpha\subseteq I$ for all sufficiently
large $\alpha$ with the following properties.

1. If $\alpha<\gamma$ and $i\in G_\alpha\cap G_\gamma$, then $\alpha\,R_i\,\gamma$.
2. For each such $\alpha$ there is a finite list of increasing pairs such that $G_\alpha$
   contains every index whose relation contains all pairs on the list.

Here is the use of finiteness. Apply the second principle on the cofinal set furnished by
the first. The distinguished filter contains the meet $y_\alpha$ of the Boolean values
specified by each finite list. Any filter containing both $y_\alpha$ and $y_\gamma$ verifies
the required comparison. Since the filters cover the quotient, $y_\alpha\wedge y_\gamma$
forces that comparison. These values supply compatible pieces of a branch. Applying the
argument below arbitrary conditions gives the assertion with Boolean value one.

Call $(\tau,\xi)$ a **good pair** for $B$ if $\tau<\xi$, $\xi$ is regular and remains so,
every ground set of size less than $\xi$ is a partial image of $\tau$ in the Boolean
extension, and a presentation of $B$ satisfies both principles.

**Theorem 4.1.** *Suppose $\tau$ is infinite and $(\tau,\xi)$ is a good pair for $B$.
If $A$ is centered over $B$ by fewer than $\tau$ filters, $A$ preserves the regularity of
$\xi$ and gives a cofinal branch to every tree of height $\xi$ and width at most $\tau$.*

The conclusion needed in applications is the branch assertion in $A$. There is no need to
establish coherent choices again in $A$.

## 5. Successors of singular cardinals

Let $\nu$ be singular, $\eta=\operatorname{cf}(\nu)$ and
$\langle\kappa_i:i<\eta\rangle$ an increasing sequence cofinal in $\nu$.
Recall the two uses of an embedding in the argument of Magidor and Shelah. First take a
critical point above $\eta$ and a node in the image tree above $\sup j\mathbin{''}\nu^+$.
Code the predecessors at levels $j(\alpha)$ by ordinals below $j(\nu)$. On a cofinal set of
levels a single $j(\kappa_i)$ bounds the codes. Elementarity gives connections between the
corresponding old levels using a bounded set of labels. A second embedding with critical point
above this bound gives a branch through the resulting narrow system.

### The assertion at the limit

We say that $\nu$ is **good singular** for $B$ if the following holds for each
$\eta<\kappa\leq\nu$. Let $A$ be the inverse limit of a system over $B$ of cardinality
less than $\kappa$, whose backward maps preserve joins of length less than $\kappa$.
Assume a cofinal family of stages indexed by the ground model $\eta$, allowing
repetitions. Each of these stages is centered over $B$ by fewer than $\nu$ filters, each
$\kappa$-complete. In $V^A$ every tree of height $(\nu^+)^V$ and
width at most $|\nu|$ is to have a cofinal branch.

This formulation includes the case in which $\nu$ has been collapsed. It also includes a
single sufficiently centered extension. In a proper inverse limit there may be $\nu$ filters
altogether. Retain the stage at which a comparison is witnessed as a rank. At each rank
there are fewer than $\nu$ labels. The first use of an embedding now bounds the rank as
well as the labels.

### Changing the order

Write $W$ for the forcing under consideration. The factorization needed to lift the embeddings
is available for an ordering $F$ on the same conditions with fewer comparisons. The identity
projects $F$ onto $W$. Consequently a tree given in $V^W$ can first be considered in $V^F$.

The relevant hypothesis on $F$ is [`IsSuitableAt`](../NoAronszajn/SingularSuccessors/CofinalBranches.lean).
It includes the strong limit assumption on $\nu$, preservation of the regularity of $\nu^+$,
a bound on short sequences, and suitable factorizations at cofinally many $a<\nu$.
For each such $a$ we need two factorizations, at $a$ and at a larger $t\leq\nu$,
allowing an auxiliary partial ordering satisfying the specified Knaster hypothesis.
The [generic ultrafilter condition](../NoAronszajn/SingularSuccessors/GenericUltrafilters.lean)
specifies the extra forcing and the preservation requirements.

In a [ranked tree](../NoAronszajn/SingularSuccessors/NarrowSystems.lean) one has fewer than
$\nu$ keys and, at each rank, fewer than $\nu$ labels. The assertion that a pair of levels
is read using a given key is upward closed in the rank. If two levels are read against a
common higher level with the same key and rank, a strengthening witnesses the connection
between the two lower levels at that rank. The common key is essential to narrowing.
Use $a$ copies of the lifting forcing. The cut at $a$ permits the pigeonhole argument.
The cut at $t$ bounds the levels of possible intersections of different copies.
When a set of labels has been fixed, take the next $a$ above its size. Thus the
same cardinal counts the copies and bounds the number of possible labels strictly.
This gives coherent choices and a cofinal line at some rank.

Write the projections as $F\longrightarrow E\longrightarrow W$. There are two distinct
arguments here.

1. The first quotient is covered by at most $\nu$ linked pieces. A single piece supplies
   compatible decisions on cofinally many levels. This gives the **existence** of a line
   with the indicated label in the smaller extension. Coherent choices descend as well.
   An arbitrary cofinal subset of a branch need not itself descend.
2. From $E$ one works over the inverse limit in the definition of good singularity. The
   filters there give the groups of relations for the coherent choices. In the amalgamated
   forcing one argues that, if a branch cannot be obtained below a strengthening, the
   possible ranks can be excluded in succession at one level. The argument uses the
   [return hypotheses](../NoAronszajn/SingularSuccessors/AmalgamatedBranches.lean#L388 "TreeProperty.Posets.ReturnData"),
   including the bound on short sequences, preservation at cofinally many heights, absence
   of new $\nu$-sequences in the intermediate quotient, and lower bounds for the specified
   names for descending sequences with a common tag.

The length of the recursion in the second argument is the cofinality of $\nu$ **in the
extension**. An initial segment of the old length might already be cofinal there. The proof
asks for lower bounds when the proper initial segments of the named sequence are bounded.
This is where using names, as opposed to checking closure on ground model sequences, is
indispensable.

## 6. The iteration

From Fact 1.1 choose an increasing sequence $\langle s(\alpha):\alpha<T\rangle$ of
inaccessible cardinals carrying the measures and size functions of §1, with
$s(\alpha)>|\alpha|$. An inaccessible $t<T$ is **eligible** if $s(\alpha)<t$ for
$\alpha<t$. Order the pairs $i=(t,d)$ lexicographically, where $t$ is eligible and
$d<t$ is an uncountable cardinal. Write

$$
 W_i=P_i*\dot Q_i,\qquad B_i=\mathrm{RO}(W_i),
$$

where $P_i$ is the part of the iteration strictly before $i$. A support has fewer than
$t$ members at indices with first coordinate less than $t$, for each eligible $t$.
The base $B_i$ is used for a run of length $d$ at $t$ when $d$ is regular.

### The cardinals at an index

Assign to $i$ a sequence of places of order type $1+d+\omega$. At a place $p$ take
$b_p<a_p<\xi_p$ from the sequence $s$. The triples increase strictly from place to place
and from index to index. All the cardinals at $i$ lie strictly between $t$ and the next
eligible cardinal, if there is one.

The first $\xi_p$ is denoted by $\theta_i$. Call the remaining $\xi_p$ the **heights**.
The first $d$ heights form the row and are the cardinals $|H_\alpha|$ of §3. The third
height after the row is the length $a_i$ of $B_i$. Write $\nu_i$ for the supremum of
all the heights, and $b_i$ for the first $b_p$.

The predecessor $\tau_p$ of a height $\xi_p$ is $\xi_q$ if $q$ immediately precedes $p$.
Otherwise put $\tau_p=\mu^+$, where $\mu=\sup_{q<p}\xi_q$. In the latter case there
are two obligations, one at $\mu^+$ and one at $\xi_p$.

### The dependence of the factors

For each place $p$ prepare $\xi_p$ over $P_i$ and the earlier preparations. The preparation
$L_p$ has a Cohen part with conditions of size less than $b_p$ and a lottery iteration with
Easton support. At appropriate inaccessible $c$ between $a_p$ and $\xi_p$ the lottery ranges
over names for directed closed orders with a prescribed size bound. That bound is supplied
by the Menas function. A stage sees preceding lottery stages, the Cohen part below $c$ and
all earlier preparations.

At each height put a Mitchell forcing $M(\beta,\tau_p,\xi_p)$ beside the preparations.
It is defined over $P_i$ and the preparations strictly before $p$. If $q$ is the immediate
predecessor of $p$, use $\beta=a_q$. If there is no such predecessor, take $q$ to be the
first place and again use $a_q$. The names in the Cohen part use only $P_i$ and the
preparations strictly before $q$.

Thus there is full support in the sequence of preparations and in the product of the
Mitchell forcings, subject to the internal support restrictions of the factors. The
preparations are successive. The Mitchell forcings are independent of one another in the
precise sense that none of their defining names requires a preceding Mitchell generic.

**Lemma 6.1.** *At each index $i$ the following hold.*

1. *$|P_i|<b_i$, and $\dot Q_i$ is forced to be directed closed for families of cardinality
   less than $b_i$.*
2. *At $c=\theta_i$ and at each height $c$ there is a projection to $W_i$ from the product of
   a forcing closed under descending sequences of length less than $c$ and a forcing with
   the $c$-chain condition. In particular the regularity of $c$ is preserved.*
3. *The part over which the Mitchell forcing at $\xi_p$ is defined has size less than $a_p$.*

For (2) put each preparation and each collapse at its own place, and put a Cohen coordinate
of width $a_q$ at $q$. Under uniform comparison the steps beyond the cut are closed. Up to
the cut one uses the $\Delta$-system argument. For the preparation at the cut, the sizes of
the supports need not have a common bound below $c$. A normal measure is used to press down
the part below the stage in question. These factorizations will be needed cofinally often
below a singular cardinal.

## 7. Verification at the heights

### Preparation and lifting

Fix $p$ and let $\xi=\xi_p$. Denote the earlier forcing and the preparations before $p$
by $M$, and the preparation at $p$ by $L$. Suppose that $\dot Q$ is a name over $M*L$ for
a forcing of size less than $T$ directed closed for families of size less than $\xi$.
Choose the ground model measure so that $j(f)(\xi)$ is large enough for $\dot Q$.
The stage $\xi$ of $j(L)$ sees $L$. One can therefore choose the forcing named by
$\dot Q$ at that stage. A master condition is obtained by taking a lower bound for the
image of the filter. This is the use of the Menas function. The function bounds a size.
It need not predict a name.

There is a complication. The Cohen factors of width $a_p$ in the subsequent construction
are too narrow for this argument, and the next collapse depends on them. Compare the next
steps uniformly over these Cohen factors, requiring the comparison to hold for all their
conditions. For this ordering the required lower bounds are available over $M*L$.
It is the uniformly compared forcing that is absorbed. Returning to the actual ordering
requires a separate argument.

### The branch argument

A point above the image of all the old levels of a system need not use the same relation
at every level. Its predecessors give pieces of branches, one for each relation, which
together cover the levels. The descent argument keeps a cover until the last step.

**Theorem 7.1.** *Under the presentation hypotheses at a prepared height, a cover by fewer
than $\tau$ pieces descends through the residual forcing with fewer than $\tau$ pieces.
On passing from uniform to actual comparison and removing the tail, one obtains a cover
of all sufficiently high levels by fewer than $\xi$ pieces.*

Here is the splitting argument for the second assertion. Consider two uniform extensions
which are compatible in the actual ordering. For each relation, either one can extend the
two conditions to force incompatible decisions for that relation, or this is impossible.
In the former case make the extensions. In the latter case the common possibilities give
a piece of a branch in the smaller extension.

A fresh Cohen bit in the preparation chooses between the two uniform extensions. Repeat
this construction on a binary tree of height $b_p$. The Cohen subsets give $\xi$ paths,
and lower bounds along them can be taken. On a fixed sufficiently high level, two of the
paths decide the same node for the same relation. At their first divergence the incompatible
case for that relation is impossible. The piece obtained in the other case contains the
node. Varying the level gives the cover. The residual forcing is handled by the analogous
construction at the width of the Mitchell forcing itself.

Two details of the argument are significant. Small supports outside a common root are
separated at successive splittings. The conditions attached to a path are then compatible
with those used at all sufficiently late splittings. Also the new narrow Cohen factors
belong with the companion, while the factors of width $a_p$ belong with the separately
closed forcing. Both must still be removed. For the last quotient, use the literal
condition as a colour. Two compatible colours which occur in the quotient can be
merged there. For partial functions one takes the union, then fills the missing
entries. A bound on disagreements for pairs of colours gives the cofinal branch.
The same argument with equality of colours applies to the linked pieces in §5.

**Theorem 7.2.** *For each height $\xi_p$ of $i$ the pair $(\tau_p,\xi_p)$ is good for $B_i$.*

The [presentation theorem](../NoAronszajn/PreparedCardinals/PrinciplesAtAPreparedCardinal.lean)
requires bounds on the possible answers to fewer than $\tau_p$ questions about disagreements.
At an inaccessible predecessor the chain condition and the closed factor give these bounds.
For $\tau_p=\mu^+$ divide the questions into $\operatorname{cf}(\mu)$ sets of size less
than $\mu$. Use a different cut of Lemma 6.1 for each set. This verifies the relevant
base and level hypotheses in addition to the bound on the size of the earlier forcing.

### Limits of heights

**Theorem 7.3.** *Let $p$ be a height with a nonempty initial segment of places having no
last member. Then $\mu=\sup_{q<p}\xi_q$ is good singular for $B_i$.*

Compare all the collapse coordinates uniformly over their Cohen parts. In the resulting
ordering the factors outside the preparations depend only on $P_i$ and the relevant
preparations. At a cut $\xi_h<\mu$ beyond the extra Cohen place, take $a=\xi_h$
and $t=\xi_{h+1}$. Use the measure at $\xi_{h+3}$. The Cohen factor of width
strictly between $a$ and $t$ serves $h+2$ and has size below the critical point.
The new factors of small width have the requisite chain condition, and those of
large width have the requisite closure. The uniform ordering is therefore suitable.
The two descent arguments of §5 give the assertion for the actual base.

### Bridges

Let $k=(t',d')$ and $i=(t,d)$ with $t'<t$. The requirements at the separate indices
leave open the successor of $\nu_k$ and the interval from it to $\theta_i$. Place the
additional forcing

$$
 \dot R=M(\beta,\nu_k^+,\theta_i)
$$

beside $\dot Q_i$ over $P_i$ and let $A$ be the completion of $P_i*(\dot Q_i\times\dot R)$.
The Cohen part of $\dot R$ has the width and the dependence of an old Cohen coordinate.
More precisely, number the heights following the row of $k$ from zero. The length is at
height 2, the factorization is at height 3 and the width comes from the place of height 4.
This leaves room to protect the subsets of $a_k$.

**Theorem 7.4.** *For the bridge algebra $A$ the following hold.*

1. *The heights following the row of $k$ are preserved, and successive ones form good pairs.*
2. *$\nu_k$ is good singular.*
3. *$(\nu_k^+,\theta_i)$ is a good pair.*
4. *$\theta_i$ is preserved and forms a good pair with the first height of $i$.*

The old heights are treated by separating the Cohen part of the bridge and verifying the
lower-bound condition on the remaining forcing. At $\theta_i$ use the preparation at the
first place of $i$. At the first height use Theorem 7.2 with the additional forcing beside it.

To see absorption let $C$ be a small extension of $A$ in the sense of §3, good through
$a_k$. Up to the first height of $i$, a ground model regular cardinal above $a_k$ lies
in a collapsed interval, is the upper end of a good pair, or is $\nu_k^+$. In the second
case use Theorem 4.1. In the third use Theorem 7.4(2) with the filters from a dense set
for the quotient. Above the first height return to $B_i$. The quotient of $A$ over
$B_i$ has density at most $\theta_i$, so at most $\theta_i$ filters are needed over
$B_i$. Theorems 7.2 and 7.3 apply. The map from $B_i$ to $A$ is injective and adds
no subsets of $a_k$. This proves exactly the absorption required for the amalgams of §3.

## 8. Conclusion

Let $\delta<T$ be regular uncountable and $t>\delta$ eligible. Use the index $(t,\delta)$.
The indices with first coordinate less than $t$ give the root forcing of §3. The remaining
indices through $(t,\delta)$ give its directed closed second factor. The bridges provide
the absorbing extensions. At each limit of the row, Theorem 7.3 applies to its supremum.
Theorems 7.2 and 7.3 handle the subsequent heights and limits. At a proper initial segment
we need only the cofinal map into $t$ given by the limit argument. Its ground model index
may have been collapsed earlier.

It remains to see that the terminal forcing has a condition. Choose an eligible $t$ and
take $i=(t,\omega_1)$. Beside $W_i$ force with finite sequences from $\theta_i$.
Below the first height of $i$ every ordinal is now countable. This gives the first
alternative of §2 through that height. Above it the extension is centered over $B_i$ by at
most $\theta_i$ filters, and the preceding argument applies. The resulting nonzero algebra
gives the first condition.

Theorem 3.1 now applies, and Theorems 3.2 and 2.2 give the required model. $\square$

The proof of [well-foundedness](../NoAronszajn/BooleanModels/WellFoundedModel.lean)
precedes the [collapse](../NoAronszajn/ModelsOfZFC/SmallModels.lean#L155). The
[main theorem](../NoAronszajn/Conclusion/MainTheorem.lean#L150) gives a countable
transitive model. The use of a Vopěnka cardinal to choose matching sites is sufficient.
The optimal hypothesis remains open.

## 9. Dictionary

In the following table the links lead to source lines in this revision. The project
usually writes $\kappa$ for $T$. Within a proof the notation for an intermediate height
may differ from the notation here. See also the [chapter index](CHAPTERS.md).


### Forcing

| Argument | Lean declarations |
| --- | --- |
| projection | [`Posets.Projection`](../NoAronszajn/Forcing/SystemsAndTrees.lean#L262 "TreeProperty.Posets.Projection") |
| P-name for a partial ordering | [`Iterations.PosetName`](../NoAronszajn/Forcing/TwoStepIterations.lean#L157 "TreeProperty.Iterations.PosetName") |
| two-step iteration P ∗ Q̇ | [`PosetName.TwoStep`](../NoAronszajn/Forcing/TwoStepIterations.lean#L203 "TreeProperty.Iterations.PosetName.TwoStep") |
| directed closure below $a$ | [`PosetName.IsDirectedClosed`](../NoAronszajn/Forcing/TwoStepIterations.lean#L197 "TreeProperty.Iterations.PosetName.IsDirectedClosed") |
| an extension adds no new subsets of a | [`StageMaps.AddsNoSubsets`](../NoAronszajn/BooleanModels/NoNewSubsets.lean#L293 "TreeProperty.StageMaps.AddsNoSubsets") |
| the regularity of a cardinal is preserved | [`TreeProperty.PreservesRegular`](../NoAronszajn/Forcing/ChainConditions.lean#L544 "TreeProperty.PreservesRegular") |
| centered over B, the filters are complete | [`TreeProperty.Centering`](../NoAronszajn/BooleanExtensions/CenteredExtensions.lean#L94 "TreeProperty.Centering")<br>[`Centering.IsComplete`](../NoAronszajn/BooleanExtensions/CenteredExtensions.lean#L119 "TreeProperty.Centering.IsComplete") |
| a dense set for the quotient C/B | [`StageMaps.IsDenseOver`](../NoAronszajn/BooleanModels/NoNewSubsets.lean#L410 "TreeProperty.StageMaps.IsDenseOver") |

### §1

| Argument | Lean declarations |
| --- | --- |
| Vopěnka cardinal | [`NoAronszajn.IsVopenka`](../NoAronszajn/Statement.lean#L35 "NoAronszajn.IsVopenka") |
| the conclusion | [`NoAronszajn.ZFC`](../NoAronszajn/Statement.lean#L66 "NoAronszajn.ZFC")<br>[`NoAronszajn.NoAronszajnTreesAboveOmega1`](../NoAronszajn/Statement.lean#L178 "NoAronszajn.NoAronszajnTreesAboveOmega1") |
| Fact 1.1 | [`TreeProperty.exists_anticipatesBelow`](../NoAronszajn/LargeCardinals/CardinalsWithMeasures.lean#L212 "TreeProperty.exists_anticipatesBelow") |
| Fact 1.2 | [`TreeProperty.exists_typeEmbedding`](../NoAronszajn/LargeCardinals/VopenkaPrinciple.lean#L630 "TreeProperty.exists_typeEmbedding") |

### §2

| Argument | Lean declarations |
| --- | --- |
| the Boolean value of "C is good at d" | [`TreeProperty.goodVal`](../NoAronszajn/BooleanModels/Goodness.lean#L430 "TreeProperty.goodVal") |
| good up to a | [`Goodness.IsGoodUpTo`](../NoAronszajn/BooleanModels/Goodness.lean#L515 "TreeProperty.Goodness.IsGoodUpTo") |
| goodness under homomorphisms, Lemma 2.1 | [`TreeProperty.goodVal_map`](../NoAronszajn/BooleanModels/Goodness.lean#L435 "TreeProperty.goodVal_map")<br>[`IsGoodUpTo.map`](../NoAronszajn/BooleanModels/Goodness.lean#L521 "TreeProperty.Goodness.IsGoodUpTo.map") |
| Theorem 2.2 | [`TreeProperty.ThreeProperties`](../NoAronszajn/BooleanModels/ThreeProperties.lean#L102 "TreeProperty.ThreeProperties")<br>[`ThreeProperties.exists_model`](../NoAronszajn/BooleanModels/ThreeProperties.lean#L115 "TreeProperty.ThreeProperties.exists_model") |
| witnesses and the choice of ultrafilter | [`BV.witness`](../NoAronszajn/BooleanModels/WellFoundedModel.lean#L87 "TreeProperty.BV.witness")<br>[`BV.leastAt_dense`](../NoAronszajn/BooleanModels/WellFoundedModel.lean#L52 "TreeProperty.BV.leastAt_dense")<br>[`BV.ranked_ultra`](../NoAronszajn/BooleanModels/WellFoundedModel.lean#L66 "TreeProperty.BV.ranked_ultra") |
| the elementary substructure and its collapse | [`BV.wellFounded_submodel`](../NoAronszajn/BooleanModels/WellFoundedModel.lean#L102 "TreeProperty.BV.wellFounded_submodel")<br>[`ZFC.elementary`](../NoAronszajn/ModelsOfZFC/SmallModels.lean#L107 "NoAronszajn.ZFC.elementary")<br>[`ZFC.collapse`](../NoAronszajn/ModelsOfZFC/SmallModels.lean#L155 "NoAronszajn.ZFC.collapse") |

### §3

| Argument | Lean declarations |
| --- | --- |
| the bases | [`TerminalForcing.BaseSystem`](../NoAronszajn/TerminalForcing/Conditions.lean#L108 "TreeProperty.TerminalForcing.BaseSystem") |
| conditions, extensions | [`TerminalForcing.Condition`](../NoAronszajn/TerminalForcing/Conditions.lean#L221 "TreeProperty.TerminalForcing.Condition")<br>[`TerminalForcing.Extension`](../NoAronszajn/TerminalForcing/Conditions.lean#L127 "TreeProperty.TerminalForcing.Extension") |
| the admissibility of a condition | [`TerminalForcing.IsConditionAlgebra`](../NoAronszajn/TerminalForcing/Conditions.lean#L214 "TreeProperty.TerminalForcing.IsConditionAlgebra")<br>[`TreeProperty.IsAdmissible`](../NoAronszajn/BooleanExtensions/Amalgams.lean#L440 "TreeProperty.IsAdmissible") |
| a condition decides a set | [`Condition.Decides`](../NoAronszajn/TerminalForcing/DecidingDenseSets.lean#L107 "TreeProperty.TerminalForcing.Condition.Decides") |
| Theorem 3.1 and the construction of an extension | [`TerminalForcing.IsRich`](../NoAronszajn/TerminalForcing/DecidingDenseSets.lean#L125 "TreeProperty.TerminalForcing.IsRich")<br>[`RunAt.decide`](../NoAronszajn/TerminalForcing/DecidingDenseSets.lean#L393 "TreeProperty.TerminalForcing.RunAt.decide")<br>[`HasRuns.isRich`](../NoAronszajn/TerminalForcing/DecidingDenseSets.lean#L498 "TreeProperty.TerminalForcing.HasRuns.isRich") |
| Theorem 3.2 | [`IsRich.threeProperties`](../NoAronszajn/TerminalForcing/DecidingDenseSets.lean#L248 "TreeProperty.TerminalForcing.IsRich.threeProperties") |
| what is needed for a run | [`TerminalForcing.RunAt`](../NoAronszajn/TerminalForcing/Candidates.lean#L94 "TreeProperty.TerminalForcing.RunAt") |
| candidates | [`TerminalForcing.Candidate`](../NoAronszajn/TerminalForcing/Candidates.lean#L244 "TreeProperty.TerminalForcing.Candidate") |
| absorbing between a and ξ, an absorbing extension | [`TreeProperty.Absorbs`](../NoAronszajn/BooleanExtensions/Amalgams.lean#L508 "TreeProperty.Absorbs")<br>[`TreeProperty.AbsorbingExtension`](../NoAronszajn/BooleanExtensions/Amalgams.lean#L515 "TreeProperty.AbsorbingExtension") |
| the product of the amalgams | [`RunAt.productStage`](../NoAronszajn/TerminalForcing/Candidates.lean#L290 "TreeProperty.TerminalForcing.RunAt.productStage") |
| (X↾x, ξ) is a condition | [`TerminalForcing.exists_condition_extending`](../NoAronszajn/TerminalForcing/Conditions.lean#L331 "TreeProperty.TerminalForcing.exists_condition_extending") |
| the bound f(t) | [`RunAt.exists_bound`](../NoAronszajn/TerminalForcing/Candidates.lean#L363 "TreeProperty.TerminalForcing.RunAt.exists_bound") |
| the map from $X_{\alpha+1}$ to $X_\alpha$ | [`OneStep.exists_step`](../NoAronszajn/TerminalForcing/OneStep.lean#L340 "TreeProperty.OneStep.exists_step") |
| the products and their operations, as constants for Fact 1.2 | [`OneStep.DataAt`](../NoAronszajn/TerminalForcing/ActionOfAnEmbedding.lean#L123 "TreeProperty.OneStep.DataAt")<br>[`OneStep.StepConstant`](../NoAronszajn/TerminalForcing/ActionOfAnEmbedding.lean#L147 "TreeProperty.OneStep.StepConstant") |
| the master condition for all candidates | [`OneStep.exists_masterCondition`](../NoAronszajn/TerminalForcing/PlacesForRuns.lean#L156 "TreeProperty.OneStep.exists_masterCondition")<br>[`OneStep.exists_agree_below`](../NoAronszajn/TerminalForcing/PlacesForRuns.lean#L177 "TreeProperty.OneStep.exists_agree_below") |
| lifting rows to the limit | [`StageMaps.IsFineNormal.exists_lift`](../NoAronszajn/BooleanExtensions/InverseSystems.lean#L114 "TreeProperty.StageMaps.IsFineNormal.exists_lift")<br>[`InverseLimits.Continuous.liftRows`](../NoAronszajn/BooleanModels/InverseLimits.lean#L342 "TreeProperty.InverseLimits.Continuous.liftRows") |
| all steps at one cardinal t | [`TerminalForcing.exists_place_with_steps`](../NoAronszajn/TerminalForcing/PlacesForRuns.lean#L400 "TreeProperty.TerminalForcing.exists_place_with_steps") |
| what is required of the bases | [`TerminalForcing.AllowsRun`](../NoAronszajn/TerminalForcing/PlacesForRuns.lean#L220 "TreeProperty.TerminalForcing.AllowsRun")<br>[`TerminalForcing.HasPlacesForRuns`](../NoAronszajn/TerminalForcing/PlacesForRuns.lean#L451 "TreeProperty.TerminalForcing.HasPlacesForRuns") |
| the model from the terminal forcing | [`HasPlacesForRuns.exists_model`](../NoAronszajn/TerminalForcing/PlacesForRuns.lean#L461 "TreeProperty.TerminalForcing.HasPlacesForRuns.exists_model") |

### §4

| Argument | Lean declarations |
| --- | --- |
| M(β,τ,ξ), its two coordinates | [`MitchellParameters.forcing`](../NoAronszajn/MitchellForcing/TheForcing.lean#L134 "TreeProperty.MitchellParameters.forcing")<br>[`MitchellParameters.cohen`](../NoAronszajn/MitchellForcing/TheForcing.lean#L108 "TreeProperty.MitchellParameters.cohen")<br>[`MitchellParameters.second`](../NoAronszajn/MitchellForcing/TheForcing.lean#L127 "TreeProperty.MitchellParameters.second") |
| the cardinals between τ and ξ are collapsed | [`MitchellParameters.collapses`](../NoAronszajn/MitchellForcing/TheForcing.lean#L219 "TreeProperty.MitchellParameters.collapses") |
| the lifting of an embedding | [`Iterations.EmbeddingLifts`](../NoAronszajn/MitchellForcing/LiftingEmbeddings.lean#L155 "TreeProperty.Iterations.EmbeddingLifts") |
| the tree property for systems | [`TreeProperty.TreePropertyForSystems`](../NoAronszajn/Forcing/SystemsAndTrees.lean#L138 "TreeProperty.TreePropertyForSystems") |
| coherent choices | [`Iterations.CoherentChoicesAt`](../NoAronszajn/Forcing/BranchLemmas.lean#L194 "TreeProperty.Iterations.CoherentChoicesAt") |
| good pair | [`Centering.IsGoodPair`](../NoAronszajn/BooleanExtensions/CoherentChoices.lean#L568 "TreeProperty.Centering.IsGoodPair") |
| Theorem 4.1 | [`Centering.preservesRegular`](../NoAronszajn/BooleanExtensions/CenteredExtensions.lean#L301 "TreeProperty.Centering.preservesRegular")<br>[`Centering.treesVal_eq_top`](../NoAronszajn/BooleanExtensions/CoherentChoices.lean#L583 "TreeProperty.Centering.treesVal_eq_top") |

### §5

| Argument | Lean declarations |
| --- | --- |
| good singular cardinal | [`TreeProperty.IsGoodSingular`](../NoAronszajn/BooleanExtensions/GoodLimits.lean#L127 "TreeProperty.IsGoodSingular") |
| a single extension | [`IsGoodSingular.of_centering`](../NoAronszajn/BooleanExtensions/GoodLimits.lean#L331 "TreeProperty.IsGoodSingular.of_centering") |
| F factors at a | [`Posets.FactorsUpToProjection`](../NoAronszajn/Forcing/NamesAndQuotients.lean#L382 "TreeProperty.Posets.FactorsUpToProjection") |
| suitable at ν, what follows from it | [`Posets.IsSuitableAt`](../NoAronszajn/SingularSuccessors/CofinalBranches.lean#L448 "TreeProperty.Posets.IsSuitableAt")<br>[`IsSuitableAt.coherentChoices`](../NoAronszajn/SingularSuccessors/CofinalBranches.lean#L457 "TreeProperty.Posets.IsSuitableAt.coherentChoices")<br>[`IsSuitableAt.someRankHasBranch`](../NoAronszajn/SingularSuccessors/CofinalBranches.lean#L466 "TreeProperty.Posets.IsSuitableAt.someRankHasBranch") |
| ranked trees, they have cofinal branches | [`TreeProperty.RankedTree`](../NoAronszajn/SingularSuccessors/NarrowSystems.lean#L86 "TreeProperty.RankedTree")<br>[`TreeProperty.SomeRankHasBranch`](../NoAronszajn/SingularSuccessors/NarrowSystems.lean#L124 "TreeProperty.SomeRankHasBranch") |
| linked descent to the intermediate order | [`SomeRankHasBranch.descend`](../NoAronszajn/SingularSuccessors/NarrowSystems.lean#L130 "TreeProperty.SomeRankHasBranch.descend") |
| return via amalgamation and closure | [`ReturnData.isGoodSingular`](../NoAronszajn/SingularSuccessors/GoodSingularCardinals.lean#L72 "TreeProperty.Posets.ReturnData.isGoodSingular") |
| good singular cardinals from suitable orderings | [`Division.isGoodSingular`](../NoAronszajn/SingularSuccessors/GoodSingularCardinals.lean#L116 "TreeProperty.FullSupportIteration.Division.isGoodSingular") |

### §6

| Argument | Lean declarations |
| --- | --- |
| the sequence s, eligible cardinals | [`GlobalIteration.Parameters`](../NoAronszajn/GlobalIteration/Parameters.lean#L85 "TreeProperty.GlobalIteration.Parameters")<br>[`Parameters.IsEligible`](../NoAronszajn/GlobalIteration/Parameters.lean#L126 "TreeProperty.GlobalIteration.Parameters.IsEligible") |
| index | [`GlobalIteration.SmallIndex`](../NoAronszajn/GlobalIteration/Parameters.lean#L182 "TreeProperty.GlobalIteration.SmallIndex") |
| the cardinals b_p < a_p < ξ_p of a place | [`SmallIndex.prep`](../NoAronszajn/GlobalIteration/Parameters.lean#L302 "TreeProperty.GlobalIteration.SmallIndex.prep") |
| the length a_i, the supremum ν_i | [`SmallIndex.length`](../NoAronszajn/GlobalIteration/Parameters.lean#L363 "TreeProperty.GlobalIteration.SmallIndex.length")<br>[`SmallIndex.supHeights`](../NoAronszajn/GlobalIteration/Parameters.lean#L367 "TreeProperty.GlobalIteration.SmallIndex.supHeights") |
| the predecessor of a height | [`IndexData.pred`](../NoAronszajn/GlobalIteration/PlacesAndHeights.lean#L175 "TreeProperty.PartialMemory.IndexData.pred") |
| iterations with memory | [`TreeProperty.UniformIteration`](../NoAronszajn/PreparedCardinals/UniformIterations.lean#L151 "TreeProperty.UniformIteration") |
| the preparation of a cardinal | [`PartialMemory.Preparation`](../NoAronszajn/PreparedCardinals/PreparationOfACardinal.lean#L100 "TreeProperty.PartialMemory.Preparation")<br>[`Preparation.iteration`](../NoAronszajn/PreparedCardinals/PreparationOfACardinal.lean#L191 "TreeProperty.PartialMemory.Preparation.iteration") |
| the preparations, one after the other | [`IndexData.line`](../NoAronszajn/GlobalIteration/PlacesAndHeights.lean#L308 "TreeProperty.PartialMemory.IndexData.line") |
| the forcing Q̇_i over a given P, for all P at the same time | [`IndexData.name`](../NoAronszajn/GlobalIteration/ForcingAtAnIndex.lean#L731 "TreeProperty.PartialMemory.IndexData.name")<br>[`IndexData.forcing`](../NoAronszajn/GlobalIteration/ForcingAtAnIndex.lean#L755 "TreeProperty.PartialMemory.IndexData.forcing") |
| the global iteration, P_i, W_i | [`Parameters.iteration`](../NoAronszajn/GlobalIteration/TheIteration.lean#L93 "TreeProperty.GlobalIteration.Parameters.iteration")<br>[`SmallIndex.IterationBelow`](../NoAronszajn/GlobalIteration/TheIteration.lean#L105 "TreeProperty.GlobalIteration.SmallIndex.IterationBelow")<br>[`SmallIndex.IterationUpTo`](../NoAronszajn/GlobalIteration/TheIteration.lean#L108 "TreeProperty.GlobalIteration.SmallIndex.IterationUpTo") |
| Lemma 6.1(1) | [`SmallIndex.prior_lt_b`](../NoAronszajn/GlobalIteration/TheIteration.lean#L157 "TreeProperty.GlobalIteration.SmallIndex.prior_lt_b")<br>[`IndexData.name_directedClosed`](../NoAronszajn/GlobalIteration/ForcingAtAnIndex.lean#L748 "TreeProperty.PartialMemory.IndexData.name_directedClosed") |
| Lemma 6.1(2) | [`Continuation.factorsBeside`](../NoAronszajn/GlobalIteration/FactoringAtAPlace.lean#L346 "TreeProperty.PartialMemory.IndexData.Surroundings.Continuation.factorsBeside") |
| Lemma 6.1(3) | [`IndexData.card_before_lt`](../NoAronszajn/GlobalIteration/PlacesAndHeights.lean#L346 "TreeProperty.PartialMemory.IndexData.card_before_lt") |

### §7

| Argument | Lean declarations |
| --- | --- |
| the lifting through a preparation | [`Preparation.exists_lifting`](../NoAronszajn/PreparedCardinals/LiftingThroughAPreparation.lean#L541 "TreeProperty.PartialMemory.Preparation.exists_lifting") |
| Menas functions | [`SizeFunction.AnticipatesBelow`](../NoAronszajn/LargeCardinals/Measures.lean#L242 "TreeProperty.SizeFunction.AnticipatesBelow") |
| pieces of branches which cover a system | [`BranchLemmas.CoveringPieces`](../NoAronszajn/MitchellForcing/LiftingEmbeddings.lean#L104 "TreeProperty.BranchLemmas.CoveringPieces") |
| uniform comparison | [`PreparedCardinal.UniformComparison`](../NoAronszajn/PreparedCardinals/BranchLemma.lean#L136 "TreeProperty.PreparedCardinal.UniformComparison") |
| Theorem 7.1, the two steps, the hypothesis for coherent choices | [`PreparedCardinal.exists_covers_of_fst`](../NoAronszajn/PreparedCardinals/BranchLemma.lean#L1312 "TreeProperty.PreparedCardinal.exists_covers_of_fst")<br>[`PreparedCardinal.exists_covers_of_uniform`](../NoAronszajn/PreparedCardinals/BranchLemma.lean#L1375 "TreeProperty.PreparedCardinal.exists_covers_of_uniform")<br>[`CoverOfBase.squareKeepsCofinality`](../NoAronszajn/PreparedCardinals/BranchLemma.lean#L413 "TreeProperty.PreparedCardinal.CoverOfBase.squareKeepsCofinality") |
| fewer than τ questions have fewer than τ answers | [`PreparedCardinal.LeavesFewAnswers`](../NoAronszajn/PreparedCardinals/FewAnswers.lean#L88 "TreeProperty.PreparedCardinal.LeavesFewAnswers")<br>[`Levels.leavesFewAnswers`](../NoAronszajn/PreparedCardinals/FewAnswers.lean#L182 "TreeProperty.PreparedCardinal.Levels.leavesFewAnswers") |
| literal compatibility and the bound on disagreements | [`Iterations.GroundPresentation`](../NoAronszajn/MitchellForcing/PresentationsInTheGroundModel.lean#L84 "TreeProperty.Iterations.GroundPresentation")<br>[`literalColors`](../NoAronszajn/PreparedCardinals/LiftedEmbedding.lean#L114 "TreeProperty.literalColors")<br>[`early_of_presentation`](../NoAronszajn/PreparedCardinals/LiftedEmbedding.lean#L128 "TreeProperty.early_of_presentation")<br>[`Posets.QuotientColoring.early_of_bound`](../NoAronszajn/Forcing/BranchLemmas.lean#L528 "TreeProperty.Posets.QuotientColoring.early_of_bound") |
| companion | [`PreparedCardinal.IsCompanion`](../NoAronszajn/PreparedCardinals/LiftedEmbedding.lean#L429 "TreeProperty.PreparedCardinal.IsCompanion") |
| the pair of a prepared cardinal | [`Preparation.principles_of_presentation`](../NoAronszajn/PreparedCardinals/PrinciplesAtAPreparedCardinal.lean#L248 "TreeProperty.PartialMemory.Preparation.principles_of_presentation") |
| Theorem 7.2, for the forcing at one index, for B_i | [`IndexData.isGoodPair`](../NoAronszajn/GoodCardinals/GoodPairsAtAnIndex.lean#L249 "TreeProperty.PartialMemory.IndexData.isGoodPair")<br>[`SmallIndex.isGoodPair_height`](../NoAronszajn/Conclusion/IterationAndBridges.lean#L110 "TreeProperty.GlobalIteration.SmallIndex.isGoodPair_height") |
| Theorem 7.3, for the forcing at one index, for B_i | [`IndexData.isGoodSingular`](../NoAronszajn/GoodCardinals/SupremaOfHeights.lean#L546 "TreeProperty.PartialMemory.IndexData.isGoodSingular")<br>[`SmallIndex.isGoodSingular_supBefore`](../NoAronszajn/Conclusion/IterationAndBridges.lean#L121 "TreeProperty.GlobalIteration.SmallIndex.isGoodSingular_supBefore") |
| the heights in the row form a good sequence | [`TreeProperty.IsGoodSequence`](../NoAronszajn/BooleanExtensions/GoodSequences.lean#L83 "TreeProperty.IsGoodSequence")<br>[`SmallIndex.isGoodSequence`](../NoAronszajn/Conclusion/IterationAndBridges.lean#L152 "TreeProperty.GlobalIteration.SmallIndex.isGoodSequence") |
| the bridge Ṙ, P_i ∗ (Q̇_i × Ṙ) | [`SmallIndex.bridge`](../NoAronszajn/Conclusion/IterationAndBridges.lean#L310 "TreeProperty.GlobalIteration.SmallIndex.bridge")<br>[`SmallIndex.WithBridge`](../NoAronszajn/Conclusion/IterationAndBridges.lean#L322 "TreeProperty.GlobalIteration.SmallIndex.WithBridge") |
| Theorem 7.4(1) and (2) | [`SmallIndex.isGoodPair_bridge_old`](../NoAronszajn/Conclusion/IterationAndBridges.lean#L353 "TreeProperty.GlobalIteration.SmallIndex.isGoodPair_bridge_old")<br>[`SmallIndex.isGoodSingular_bridge`](../NoAronszajn/Conclusion/IterationAndBridges.lean#L365 "TreeProperty.GlobalIteration.SmallIndex.isGoodSingular_bridge") |
| Theorem 7.4(3) | [`SmallIndex.isGoodPair_bridge`](../NoAronszajn/Conclusion/IterationAndBridges.lean#L376 "TreeProperty.GlobalIteration.SmallIndex.isGoodPair_bridge") |
| Theorem 7.4(4), and the cardinals above θ_i | [`SmallIndex.isGoodBetween_above`](../NoAronszajn/Conclusion/IterationAndBridges.lean#L246 "TreeProperty.GlobalIteration.SmallIndex.isGoodBetween_above") |
| A is absorbing | [`SmallIndex.bridge_absorbs`](../NoAronszajn/Conclusion/IterationAndBridges.lean#L398 "TreeProperty.GlobalIteration.SmallIndex.bridge_absorbs")<br>[`SmallIndex.exists_absorbingExtension`](../NoAronszajn/Conclusion/IterationAndBridges.lean#L436 "TreeProperty.GlobalIteration.SmallIndex.exists_absorbingExtension") |

### §8

| Argument | Lean declarations |
| --- | --- |
| the bases have all required properties | [`SmallIndex.hasPlacesForRuns`](../NoAronszajn/Conclusion/IterationAndBridges.lean#L528 "TreeProperty.GlobalIteration.SmallIndex.hasPlacesForRuns") |
| the first condition | [`SmallIndex.isAdmissible_first`](../NoAronszajn/Conclusion/IterationAndBridges.lean#L557 "TreeProperty.GlobalIteration.SmallIndex.isAdmissible_first") |
| the countable well-founded model | [`wellFoundedModel_of_vopenka`](../NoAronszajn/Conclusion/MainTheorem.lean#L130 "TreeProperty.wellFoundedModel_of_vopenka") |
| the transitive set | [`transitiveModel_of_vopenka`](../NoAronszajn/Conclusion/MainTheorem.lean#L150 "TreeProperty.transitiveModel_of_vopenka") |
| the statement for a structure $(M,E)$ | [`noAronszajnTrees_of_vopenka`](../NoAronszajn/Conclusion/MainTheorem.lean#L158 "TreeProperty.noAronszajnTrees_of_vopenka") |

## 10. Historical remarks

The problem is attributed to Foreman and Magidor in the introduction to
[Cummings, Hayut, Magidor, Neeman, Sinapova and Unger](https://arxiv.org/abs/2505.08118).
Their Theorem 1.1 gives the tree property at the regular cardinals in
$[\aleph_2,\aleph_{\omega^2+3}]$, with $\aleph_{\omega^2}$ a strong limit. The same
introduction states the consequence of Specker's theorem used in §1.

The regular successor argument follows the work of Mitchell, Abraham and
[Cummings and Foreman](https://www.sciencedirect.com/science/article/pii/S0001870897916807).
The two uses of an embedding at a singular limit and the use of systems go back to
[Magidor and Shelah](https://arxiv.org/abs/math/9501220). The local preparations use the
[lottery method of Hamkins](https://arxiv.org/abs/math/9808012) and size functions of
Menas. The inverse systems in §3 follow the pattern of Prikry and Magidor. For the use of
complete Boolean algebras as conditions in a different setting see
[Viale](https://arxiv.org/abs/1305.2058).

The particular features to check here are the choice of the embedding after the products
have been formed, the passage from uniform to actual comparison, and the absorption over
an earlier index. The [bibliography](../formalization.yaml) records the roles of the cited
works. Priority is unknown.
