# The reference chapter: for each file of src/, in load order, an
# introduction and the entries (kind, name, description); the types are
# taken from the toplevel by gen_ref.py.

V, T, E = "val", "type", "exception"

SPEC = [
("integers", r"""Checked integer arithmetic.  Coefficients are native OCaml
integers; these operations raise \texttt{Overflow} where the exact
result does not fit, instead of wrapping around.  Use them when you
compute coefficients in your own maps.""", [
(E, "Overflow", r"Raised when an exact result does not fit in a native "
 r"integer."),
(V, "add_int", r"$a + b$."),
(V, "negate_int", r"$-a$."),
(V, "subtract_int", r"$a - b$."),
(V, "multiply_int", r"$a b$."),
(V, "quotient_int", r"The quotient of $a$ by $b$, rounded towards zero; "
 r"\texttt{Invalid_argument} if $b = 0$."),
(V, "remainder_int", r"The remainder of $a$ by $b$, with the sign of $a$; "
 r"\texttt{Invalid_argument} if $b = 0$."),
(V, "absolute_int", r"$|a|$."),
(V, "gcd_int", r"The greatest common divisor, nonnegative."),
(V, "sign_power", r"$(-1)^k$."),
]),
("datatypes", r"""The data: degeneracy operators, simplices, generators,
combinations and abelian groups (Chapter~\ref{ch:data}).""", [
(T, "degeneracy", r"\texttt{Dgop [$i_1$; \dots; $i_k$]} with "
 r"$i_1 > \dots > i_k \ge 0$ is $s_{i_1} \cdots s_{i_k}$."),
(T, "simplex", r"A non-degenerate simplex."),
(T, "abstract_simplex", r"\texttt{Absm (d, x)}: the degeneracy $d$ "
 r"applied to the non-degenerate simplex $x$."),
(T, "generator", r"A generator of a chain complex."),
(T, "graded_generator", r"\texttt{Deg (d, g)}: the generator $g$ of "
 r"degree $d$ of its own complex."),
(T, "combination", r"\texttt{Cmbn (n, terms)}: an element of $C_n$, "
 r"with the terms sorted and with nonzero coefficients."),
(T, "abelian_group", r"\texttt{Ab (r, [$t_1$; \dots; $t_k$])} is "
 r"$\mathbb{Z}^r \oplus \mathbb{Z}/t_1 \oplus \dots \oplus "
 r"\mathbb{Z}/t_k$ with $1 < t_1 \mid \dots \mid t_k$."),
]),
("order", r"""The canonical orders and the equalities of the data
(Section~\ref{sec:order}).  A comparison returns a negative number,
zero or a positive number.""", [
(V, "compare_degeneracy", r"The order of degeneracy operators."),
(V, "compare_simplex", r"The canonical order of simplices."),
(V, "compare_abstract_simplex", r"The order of abstract simplices, "
 r"degeneracy first."),
(V, "compare_generator", r"The canonical order of generators."),
(V, "compare_graded_generator", r"The order of graded generators, "
 r"degree first."),
(V, "compare_combination", r"An order of combinations: degree, then "
 r"the terms."),
(V, "equal_degeneracy", r"Equality of degeneracy operators."),
(V, "equal_simplex", r"Equality of simplices."),
(V, "equal_abstract_simplex", r"Equality of abstract simplices."),
(V, "equal_generator", r"Equality of generators."),
(V, "equal_combination", r"Equality of combinations."),
(V, "equal_abelian_group", r"Equality of abelian groups."),
(V, "for_all_pairs", r"Whether \texttt{r x y} holds for every element "
 r"\texttt{x} of a list and every element \texttt{y} after it."),
]),
("combinations", r"""Combinations: the elements of the free abelian
groups $C_n$ (Section~\ref{sec:combinations}).  Kenzo:
\texttt{combinations.lisp}.""", [
(V, "zero_combination", r"The zero of $C_n$."),
(V, "generator_combination", r"The generator $g$ of $C_n$ as a "
 r"combination."),
(V, "combination_degree", r"The degree of a combination."),
(V, "combination_terms", r"Its terms (coefficient, generator)."),
(V, "combination_is_zero", r"Whether it is zero."),
(V, "add_combinations", r"The sum; the degrees must agree.  Kenzo: "
 r"\texttt{2cmbn-add}."),
(V, "scale_combination", r"$c$ times a combination.  Kenzo: "
 r"\texttt{n-cmbn}."),
(V, "negate_combination", r"The opposite.  Kenzo: \texttt{cmbn-opps}."),
(V, "subtract_combinations", r"The difference.  Kenzo: "
 r"\texttt{2cmbn-sbtr}."),
(V, "normalize_terms", r"An arbitrary list of terms sorted, merged and "
 r"without zero coefficients."),
(V, "combination_of_terms", r"The element of $C_n$ with the given terms, "
 r"in any order, possibly repeated."),
(V, "sum_combinations", r"The sum of a list of elements of $C_n$."),
(V, "coefficient", r"The coefficient of a generator."),
(V, "linear_extension", r"The linear extension of a map on generators "
 r"that raises the degree by $k$."),
(V, "combination_generators", r"The generators that occur."),
]),
("chain_complexes", r"""Chain complexes, effective chain complexes and
linear maps (Sections~\ref{sec:complexes} to~\ref{sec:maps}).  Kenzo:
\texttt{chain-complexes.lisp}.""", [
(T, "chain_complex", r"\texttt{Chcm (name, member, d)}: the set $C_n$ "
 r"as a predicate, and the differential of a generator of $C_n$."),
(T, "effective_chain_complex", r"\texttt{Eff (c, basis)}: a chain "
 r"complex with a finite basis of each $C_n$."),
(T, "linear_map", r"\texttt{Mrph (source, target, k, action)}: a linear "
 r"map of degree $k$."),
(T, "action", r"How a linear map acts: as zero, on generators (results "
 r"cached) or on combinations."),
(V, "chain_complex", r"The chain complex with the given name, membership "
 r"and differential.  Kenzo: \texttt{build-chcm}."),
(V, "complex_name", r"The name."),
(V, "complex_member", r"Whether $g$ is a generator of $C_n$."),
(V, "differential", r"The differential of a generator of $C_n$."),
(V, "differential_combination", r"The differential of an element of "
 r"$C_n$."),
(V, "effective_chain_complex", r"The effective complex with the given "
 r"basis (sorted here)."),
(V, "effective_complex", r"The chain complex of an effective complex."),
(V, "basis", r"The basis of $C_n$."),
(V, "map_on_generators", r"The linear map of degree $k$ given on "
 r"generators.  Kenzo: \texttt{build-mrph} with \texttt{:gnrt}."),
(V, "map_on_combinations", r"The linear map of degree $k$ given on "
 r"combinations.  Kenzo: \texttt{build-mrph} with \texttt{:cmbn}."),
(V, "zero_map", r"The zero map of degree $k$.  Kenzo: "
 r"\texttt{zero-mrph}."),
(V, "identity_map", r"The identity.  Kenzo: \texttt{idnt-mrph}."),
(V, "map_source", r"The source."),
(V, "map_target", r"The target."),
(V, "map_degree", r"The degree."),
(V, "map_is_zero", r"Whether the map is zero by construction."),
(V, "apply_map", r"The image of a combination.  Kenzo: \texttt{?}."),
(V, "apply_map_generator", r"The image of a generator of $C_n$.  Kenzo: "
 r"\texttt{?}."),
(V, "differential_map", r"The differential as a map of degree $-1$."),
(V, "add_maps", r"$f + g$, for maps of the same degree.  Kenzo: "
 r"\texttt{add}."),
(V, "scale_map", r"$c f$."),
(V, "negate_map", r"$-f$.  Kenzo: \texttt{opps}."),
(V, "subtract_maps", r"$f - g$.  Kenzo: \texttt{sbtr}."),
(V, "compose_maps", r"$g \circ f$ (first argument applied last).  "
 r"Kenzo: \texttt{cmps}."),
(V, "compose_maps_memoized", r"$g \circ f$, given on generators, with "
 r"its results cached."),
(V, "memoize_map", r"The same map, given on generators, with its "
 r"results cached."),
(V, "sum_maps", r"The sum of a list of maps."),
(V, "complex_with_differential", r"A complex with the membership of "
 r"another one and a new differential."),
]),
("matrices", r"""Integer matrices as lists of sparse rows, and their
diagonalization (Section~\ref{sec:homology}).  Kenzo:
\texttt{smith.lisp}.""", [
(T, "matrix", r"\texttt{Mtrx (columns, rows)}: each row the list of its "
 r"nonzero entries (column, value), increasing in the column."),
(V, "diagonal_entries", r"The absolute values of the nonzero entries of "
 r"a diagonalization."),
(V, "invariant_factors", r"The invariant factors of "
 r"$\mathbb{Z}/d_1 \oplus \dots \oplus \mathbb{Z}/d_k$."),
(V, "matrix_rank", r"The rank."),
]),
("homology", r"""Homology groups of effective chain complexes
(Section~\ref{sec:homology}).  Kenzo: \texttt{homology-groups.lisp}.""", [
(V, "differential_matrix", r"The matrix of $d_n : C_n \to C_{n-1}$, "
 r"one row for each generator of $C_n$.  Kenzo: \texttt{chcm-mat}."),
(V, "smith_homology_group", r"$H_n$.  Kenzo: \texttt{homology}."),
(V, "smith_homology_groups", r"$H_m, \dots, H_n$ (both included)."),
(V, "abelian_group_string", r"A group as a string such as "
 r'\texttt{"Z + Z/2"}.'),
]),
("elementary_complexes", r"""Elementary chain complexes
(Section~\ref{sec:effective}).  Kenzo: \texttt{chcm-elementary-op.lisp}.""", [
(V, "zero_complex", r"The zero complex."),
(V, "unit_complex", r"$\mathbb{Z}$ in degree 0, with the generator "
 r'\texttt{Symbol "Z"}.  Kenzo: \texttt{z-chcm}.'),
(V, "symbolic_differential", r"The differential of a table of "
 r"differentials (degree, name, terms), on symbols."),
(V, "valid_symbolic_tables", r"Whether a table of generators and a "
 r"table of differentials give a chain complex: no generator twice, "
 r"the entries and their terms generators of the right degrees, and "
 r"$d \circ d = 0$."),
(V, "symbolic_complex", r"The finite complex of a table of generators "
 r"(degree, name) and a table of differentials "
 r"(degree, name, terms), which must be valid "
 r"(\texttt{valid\_symbolic\_tables}).  Raises "
 r"\texttt{Invalid\_argument} otherwise."),
]),
("reductions", r"""Reductions, perturbations, the perturbation lemmas,
equivalences and effective homology (Chapter~\ref{ch:efhm}).  Kenzo:
\texttt{effective-homology.lisp}.""", [
(T, "perturbation", r"\texttt{Pert (delta, bound)}: a perturbation of "
 r"degree $-1$ with a bound on the length of its series."),
(T, "reduction", r"\texttt{Rdct (top, bottom, f, g, h)}."),
(T, "equivalence", r"\texttt{Hmeq (left, right)}: "
 r"$C \lred D \rred E$, two reductions with the same top."),
(T, "effective_homology", r"\texttt{Efhm (e, b)}: an equivalence and its "
 r"right bottom with a basis."),
(V, "reduction", r"The reduction with the given data."),
(V, "reduction_top", r"The top."),
(V, "reduction_bottom", r"The bottom."),
(V, "reduction_f", r"$f$."),
(V, "reduction_g", r"$g$."),
(V, "reduction_h", r"$h$."),
(V, "trivial_reduction", r"The reduction of a complex to itself.  Kenzo: "
 r"\texttt{trivial-rdct}."),
(V, "compose_reductions", r"The composite of a reduction (second "
 r"argument) and a reduction of its bottom (first argument).  Kenzo: "
 r"\texttt{cmps}."),
(V, "perturbation_map", r"The map of a perturbation."),
(V, "perturbation_bound", r"Its bound."),
(V, "degree_bound", r"The bound $n + 1$, for perturbations that lower "
 r"a filtration between 0 and the degree."),
(V, "perturbed_complex", r"The complex with the differential "
 r"$d + \delta$."),
(V, "retarget_map", r"The same map with another source and target."),
(V, "basic_perturbation_lemma", r"The basic perturbation lemma: returns "
 r"the new reduction and the perturbation $\delta'$ of the bottom.  "
 r"Kenzo: \texttt{basic-perturbation-lemma}."),
(V, "basic_perturbation_lemma_with_top", r"The same, with the perturbed "
 r"top complex given."),
(V, "easy_perturbation_lemma", r"The easy perturbation lemma: a "
 r"perturbation of the bottom.  Kenzo: "
 r"\texttt{easy-perturbation-lemma}."),
(V, "easy_perturbation_lemma_with_bottom", r"The same, with the "
 r"perturbed bottom complex given."),
(V, "special_perturbation_lemma", r"The basic perturbation lemma when "
 r"$\delta g = 0$; the bottom does not change.  Kenzo: "
 r"\texttt{special-bpl}."),
(V, "special_perturbation_lemma_2", r"The same when $f \delta = 0$.  "
 r"Kenzo: \texttt{special-bpl-2}."),
(V, "equivalence", r"The equivalence of two reductions with the same "
 r"top."),
(V, "left_reduction", r"The left reduction."),
(V, "right_reduction", r"The right reduction."),
(V, "equivalence_left", r"The left bottom $C$ of $C \lred D \rred E$."),
(V, "equivalence_top", r"The top $D$."),
(V, "equivalence_right", r"The right bottom $E$."),
(V, "trivial_equivalence", r"$C \lred C \rred C$.  Kenzo: "
 r"\texttt{trivial-hmeq}."),
(V, "equivalence_of_reduction", r"$C \lred C \rred E$ for a reduction "
 r"$C \rred E$."),
(V, "perturb_equivalence", r"A perturbation of the left bottom gives a "
 r"new equivalence (easy lemma on the left, basic lemma on the "
 r"right)."),
(V, "perturb_equivalence_with_left", r"The same, with the perturbed "
 r"left complex given."),
(V, "effective_homology_of_effective", r"The effective homology of an "
 r"effective complex: the trivial equivalence."),
(V, "efhm_equivalence", r"The equivalence."),
(V, "efhm_effective", r"The effective complex."),
(V, "efhm_complex", r"The complex whose effective homology it is."),
(V, "efhm_homology", r"$H_n$ of that complex."),
]),
("cones", r"""Cones of chain maps (Section~\ref{sec:cones}).  Kenzo:
\texttt{cones.lisp}.""", [
(V, "split_cone_combination", r"The parts in $B_n$ and $A_{n-1}$ of an "
 r"element of a cone."),
(V, "cone_combination", r"The element of the cone with the given "
 r"parts."),
(V, "cone", r"The cone of a chain map $A \to B$.  Kenzo: \texttt{cone}."),
(V, "effective_cone", r"The cone of a map between effective complexes, "
 r"with its basis."),
(V, "cone_diagonal_map", r"The map between cones given by two maps on "
 r"the parts.  Kenzo: \texttt{cone-2mrph-diag}."),
(V, "cone_triangle_map", r"The same with a third map from the $A$ part "
 r"to the $B$ part.  Kenzo: \texttt{cone-3mrph-triangle}."),
(V, "cone_efhm", r"The effective homology of a cone, from effective "
 r"homologies of source and target.  Kenzo: \texttt{cone-efhm}."),
]),
("bicones", r"""Bicones and the composition of equivalences
(Section~\ref{sec:bicones}).  Kenzo: \texttt{bicones.lisp}.""", [
(V, "split_bicone_combination", r"The three parts of an element of a "
 r"bicone."),
(V, "bicone_combination", r"The element with the given parts."),
(V, "bicone", r"The bicone of two reductions with the same bottom.  "
 r"Kenzo: \texttt{bicone}."),
(V, "compose_equivalences", r"The composite of $A \lred B \rred C$ and "
 r"$C \lred D \rred E$.  Kenzo: \texttt{cmps}."),
(V, "reduction_then_efhm", r"The effective homology of $C$ from a "
 r"reduction $C \rred C'$ and an effective homology of $C'$."),
]),
("tensor_products", r"""Tensor products (Section~\ref{sec:tensor}).
Kenzo: \texttt{tensor-products.lisp}.""", [
(V, "tensor_combinations", r"$x \otimes y$."),
(V, "tensor_product", r"$C \otimes D$.  Kenzo: \texttt{tnsr-prdc}."),
(V, "effective_tensor_product", r"The tensor product of two effective "
 r"complexes, nonnegatively graded."),
(V, "tensor_maps", r"$f \otimes g$ with the Koszul sign, between the "
 r"given tensor products."),
(V, "tensor_reductions", r"The tensor product of two reductions."),
(V, "tensor_equivalences", r"The tensor product of two equivalences."),
(V, "tensor_efhm", r"The effective homology of $C \otimes D$ from "
 r"effective homologies of $C$ and $D$."),
]),
("simplicial_sets", r"""Degeneracies, abstract simplices, simplicial
sets and maps, normalized chains (Chapter~\ref{ch:simplicial}).
Kenzo: \texttt{simplicial-sets.lisp}, \texttt{simplicial-mrphs.lisp}.""", [
(V, "degeneracy_indices", r"The indices of a degeneracy operator."),
(V, "degeneracy_length", r"Their number."),
(V, "degeneracy_is_identity", r"Whether it is the identity."),
(V, "degeneracy_valid", r"Whether it is a degeneracy operator on "
 r"$n$-simplices."),
(V, "insert_degeneracy", r"$s_j \circ s_K$.  Kenzo: "
 r"\texttt{1dgop*dgop}."),
(V, "compose_degeneracies", r"$s_J \circ s_K$.  Kenzo: "
 r"\texttt{dgop*dgop}."),
(V, "face_of_degeneracy", r"$d_i s_K$: the new degeneracy and, if the "
 r"face is not absorbed, the face index left."),
(V, "extract_common_degeneracy", r"The common part of two degeneracies "
 r"and the rests.  Kenzo: \texttt{extract-common-dgop}."),
(V, "abstract_dimension", r"The dimension of an abstract simplex, given "
 r"that of its non-degenerate part."),
(V, "abstract_simplex", r"A non-degenerate simplex as an abstract "
 r"simplex."),
(V, "abstract_is_degenerate", r"Whether an abstract simplex is "
 r"degenerate."),
(V, "degenerate_once", r"$s_i$ of an abstract simplex.  Kenzo: "
 r"\texttt{1dgnr}."),
(V, "degenerate", r"A degeneracy operator applied to an abstract "
 r"simplex.  Kenzo: \texttt{ndgnr}."),
(T, "simplicial_set", r"\texttt{Smst (name, member, base, face)}."),
(V, "simplicial_set", r"The simplicial set with the given data.  Kenzo: "
 r"\texttt{build-smst}."),
(V, "simplicial_set_name", r"The name."),
(V, "simplicial_member", r"Whether $x$ is a non-degenerate "
 r"$n$-simplex."),
(V, "base_point", r"The base point."),
(V, "face", r"$d_i x$ of a non-degenerate $n$-simplex (arguments $i$, "
 r"$n$, $x$)."),
(V, "abstract_face", r"$d_i$ of an abstract $n$-simplex.  Kenzo: "
 r"\texttt{a-face4}."),
(V, "abstract_member", r"Whether an abstract $n$-simplex is a simplex "
 r"of the set."),
(V, "degenerate_base_point", r"$s_{n-1} \cdots s_0$ of the base point."),
(V, "chains", r"The normalized chain complex."),
(V, "effective_chains", r"The normalized chain complex with a basis of "
 r"non-degenerate simplices."),
(V, "abstract_chain", r"The generator of an abstract simplex, 0 if it "
 r"is degenerate."),
(T, "simplicial_map", r"\texttt{Smmr (source, target, f)}."),
(V, "apply_simplicial_map", r"The image of an abstract $n$-simplex."),
(V, "simplicial_chain_map", r"The chain map of a simplicial map."),
(V, "subsets_of_size", r"The $k$-subsets of $\{0, \dots, n-1\}$ as "
 r"decreasing lists."),
(V, "sort_simplices", r"Simplices sorted in the canonical order."),
]),
("spaces", r"""Spaces: simplicial sets with effective homology
(Section~\ref{sec:spaces}).""", [
(T, "space", r"\texttt{Space (x, efhm)}: a simplicial set with the "
 r"effective homology of its normalized chains."),
(V, "space_simplicial_set", r"The simplicial set."),
(V, "space_efhm", r"The effective homology."),
(V, "space_chains", r"The normalized chain complex, as it occurs in the "
 r"effective homology."),
(V, "space_homology", r"$H_n$."),
(V, "effective_space", r"The space of a simplicial set with a finite "
 r"basis of non-degenerate simplices in each dimension."),
]),
("finite_simplicial_sets", r"""Finite simplicial sets given by tables,
spheres, Moore spaces and standard simplices
(Sections~\ref{sec:tables} and~\ref{sec:standard}).  Kenzo:
\texttt{special-smsts.lisp}, \texttt{delta.lisp}.""", [
(V, "finite_simplicial_set", r"The simplicial set of a table of entries "
 r"(dimension, name, faces).  Kenzo: \texttt{build-finite-ss}."),
(V, "valid_table", r"Whether a table gives a simplicial set: "
 r"nonnegative dimensions, a vertex, no entry twice, $n + 1$ faces for "
 r"an $n$-simplex, faces in the table, and the simplicial identities."),
(V, "table_basis", r"The non-degenerate $n$-simplices of a table."),
(V, "finite_space", r"The space of a table, which must be valid "
 r"(\texttt{valid\_table}).  Raises \texttt{Invalid\_argument} "
 r"otherwise."),
(V, "degenerate_vertex", r"$s_{n-1} \cdots s_0$ of a vertex."),
(V, "sphere", r"$S^n$, $n \ge 1$.  Kenzo: \texttt{sphere}."),
(V, "moore", r"$M(\mathbb{Z}/m, n)$, $n \ge 2$, $2 \le 2m \le n + 2$.  "
 r"Kenzo: \texttt{moore}."),
(V, "increasing_vertices", r"Whether a list is strictly increasing, "
 r"between 0 and $k$."),
(V, "vertices_face", r"A vertex list without its $i$-th element."),
(V, "delta_set", r"The simplicial set $\Delta^k$.  Kenzo: "
 r"\texttt{delta}."),
(V, "vertex_subsets", r"The increasing $(n+1)$-subsets of "
 r"$\{0, \dots, k\}$."),
(V, "delta", r"The space $\Delta^k$."),
]),
("simplicial_complexes", r"""Finite simplicial complexes given by
their facets (Section~\ref{sec:complexes-facets}).""", [
(V, "valid_facets", r"Whether a list of facets is valid: not empty, "
 r"every facet a nonempty strictly increasing list of nonnegative "
 r"vertices."),
(V, "largest_vertex", r"The largest vertex."),
(V, "complex_simplex", r"Whether a vertex list is a simplex of the "
 r"complex."),
(V, "complex_set", r"The simplicial set of the complex."),
(V, "complex_space", r"The space of the complex, for valid facets "
 r"(raises \texttt{Invalid\_argument} otherwise)."),
]),
("cartesian_products", r"""Cartesian products and the
Eilenberg--Zilber reduction (Section~\ref{sec:products}).  Kenzo:
\texttt{cartesian-products.lisp}, \texttt{eilenberg-zilber.lisp}.""", [
(V, "product_simplex", r"The simplex $(a, b)$ of a product, with the "
 r"common degeneracy extracted.  Kenzo: \texttt{2absm-acrpr}."),
(V, "disjoint_degeneracies", r"Whether two degeneracies have no index "
 r"in common."),
(V, "product_set", r"$X \times Y$.  Kenzo: \texttt{crts-prdc}."),
(V, "front_faces", r"The front faces $d_{k+1} \cdots d_n a$, "
 r"$k = n, \dots, 0$."),
(V, "back_faces", r"The back faces $d_0^{n-k} b$, $k = n, \dots, 0$."),
(V, "alexander_whitney", r"The Alexander--Whitney map "
 r"$C(X \times Y) \to C(X) \otimes C(Y)$.  Kenzo: \texttt{aw}."),
(V, "eilenberg_maclane", r"The shuffle map "
 r"$C(X) \otimes C(Y) \to C(X \times Y)$.  Kenzo: \texttt{eml}."),
(V, "shih_homotopy", r"The Shih homotopy of $C(X \times Y)$.  Kenzo: "
 r"\texttt{phi}."),
(V, "eilenberg_zilber", r"The Eilenberg--Zilber reduction "
 r"$C(X \times Y) \rred C(X) \otimes C(Y)$.  Kenzo: \texttt{ez}."),
(V, "product_space", r"The space $X \times Y$."),
]),
("simplicial_groups", r"""Simplicial groups and twisting operators
(Sections~\ref{sec:groups} and~\ref{sec:twisted}).  Kenzo:
\texttt{simplicial-groups.lisp}.""", [
(T, "simplicial_group", r"\texttt{Smgr (x, product, inverse)}: the "
 r"group laws in each dimension."),
(T, "abelian_simplicial_group", r"\texttt{Sab g}: a commutative one."),
(V, "simplicial_group", r"The simplicial group with the given data.  "
 r"Kenzo: \texttt{build-smgr}."),
(V, "group_simplicial_set", r"The underlying simplicial set."),
(V, "simplicial_product", r"The product of two abstract $n$-simplices.  "
 r"Kenzo: \texttt{a-grml4}."),
(V, "simplicial_inverse", r"The inverse.  Kenzo: \texttt{a-grin4}."),
(V, "simplicial_unit", r"The unit in dimension $n$: the degenerate "
 r"base point."),
(V, "abelian_group_of", r"The simplicial group of an abelian one."),
(T, "twisting_operator", r"\texttt{Twist (base, group, tau)}."),
(V, "twisting_base", r"The base."),
(V, "twisting_group", r"The group."),
(V, "twist", r"$\tau$ of an abstract $n$-simplex of the base, "
 r"$n \ge 1$.  Kenzo: \texttt{tw-a-sintr3}."),
]),
("loop_groups", r"""Kan's loop group (Section~\ref{sec:loopgroup}).
Kenzo: \texttt{loop-spaces.lisp}.""", [
(V, "reduce_word", r"The reduced word of a list of letters."),
(V, "normalize_loop", r"The abstract $n$-simplex of a reduced word.  "
 r"Kenzo: \texttt{normalize-loop}."),
(V, "loop_word", r"The word of an abstract simplex of $GX$."),
(V, "loop_group", r"Kan's loop group $GX$.  Kenzo: "
 r"\texttt{loop-space}."),
(V, "canonical_twisting", r"The twisting operator $X \to GX$."),
]),
("twisted_products", r"""Twisted Cartesian products and the effective
homology of total spaces (Section~\ref{sec:twisted}).  Kenzo:
\texttt{fibrations.lisp}, \texttt{serre.lisp}.""", [
(V, "twisted_product", r"$B \times_\tau G$.  Kenzo: "
 r"\texttt{fibration-total}."),
(V, "twisting_perturbation", r"The perturbation that turns "
 r"$C(B \times G)$ into $C(B \times_\tau G)$."),
(V, "base_dimension_bound", r"Its bound."),
(V, "left_degree_bound", r"The bound of the perturbation of a twisted "
 r"tensor product."),
(V, "twisted_eilenberg_zilber", r"The twisted Eilenberg--Zilber "
 r"reduction and the perturbation of the bottom.  Kenzo: "
 r"\texttt{brown-reduction}."),
(V, "fibration_total_space", r"The space $B \times_\tau G$ from the "
 r"spaces of $B$ and $G$.  Kenzo: \texttt{fibration-total-efhm}."),
]),
("coalgebras", r"""Coalgebras (Section~\ref{sec:cobar}).  Kenzo:
\texttt{coalgebras.lisp}.""", [
(T, "coalgebra", r"\texttt{Clgb (c, delta)}: a complex with a "
 r"coproduct."),
(V, "coalgebra_complex", r"The complex."),
(V, "coproduct", r"The coproduct."),
(V, "simplicial_coalgebra", r"The Alexander--Whitney coproduct of the "
 r"given chain complex of a simplicial set."),
]),
("cobar", r"""The cobar construction (Section~\ref{sec:cobar}).  Kenzo:
\texttt{cobar.lisp}.""", [
(V, "cobar_word_degree", r"The degree of a cobar word: the sum of the "
 r"$d_i - 1$."),
(V, "vertical_cobar", r"The cobar words with the differential of $C$ "
 r"only.  Kenzo: \texttt{vrtc-cobar}."),
(V, "horizontal_cobar_differential", r"The part of the differential "
 r"that comes from the coproduct."),
(V, "cobar_of_vertical", r"The cobar construction on a given vertical "
 r"cobar complex."),
(V, "cobar", r"The cobar construction of a coalgebra.  Kenzo: "
 r"\texttt{cobar}."),
(V, "cobar_map", r"The vertical cobar of a map."),
(V, "cobar_homotopy", r"The vertical cobar of a homotopy."),
(V, "cobar_reduction", r"The vertical cobar of a reduction."),
(V, "cobar_equivalence", r"The vertical cobar of an equivalence."),
(V, "cobar_words", r"The cobar words of degree $n$ on a basis.  Kenzo: "
 r"\texttt{cobar-basis}."),
(V, "effective_vertical_cobar", r"The vertical cobar of an effective "
 r"complex with $E_1 = 0$."),
(V, "cobar_bound", r"The bound of the cobar perturbation."),
(V, "cobar_efhm", r"The effective homology of a cobar construction."),
]),
("loop_spaces", r"""The effective homology of loop spaces
(Section~\ref{sec:loopspaces}).  Kenzo: \texttt{lp-space-efhm.lisp},
\texttt{ls-twisted-products.lisp}.""", [
(V, "twisted_product_contraction", r"The contraction of the chains of "
 r"$X \times_\tau GX$.  Kenzo: \texttt{crts-contraction}."),
(V, "cobar_twisting_perturbation", r"The twisting perturbation of "
 r"$\mathrm{Cobar} \otimes (C X \otimes M)$."),
(V, "loop_space", r"The space $GX$ of a 1-reduced space $X$ (raises "
 r"\texttt{Invalid\_argument} if $E_0 \ne \mathbb{Z}$ or "
 r"$E_1 \ne 0$).  Kenzo: "
 r"\texttt{loop-space}, \texttt{loop-space-efhm}."),
]),
("algebras", r"""Algebras (Section~\ref{sec:classifying}).  Kenzo:
\texttt{algebras.lisp}.""", [
(T, "algebra", r"\texttt{Algb (a, mu)}: a complex with a product."),
(V, "algebra_complex", r"The complex."),
(V, "algebra_product", r"The product."),
(V, "simplicial_group_algebra", r"The product of the given chain "
 r"complex of a simplicial group (shuffle map, then group law).  Kenzo: "
 r"\texttt{smgr-aprd}."),
]),
("bar", r"""The bar construction (Section~\ref{sec:classifying}).  Kenzo:
\texttt{bar.lisp}.""", [
(V, "bar_word_degree", r"The degree of a bar word: the sum of the "
 r"$d_i + 1$."),
(V, "vertical_bar", r"The bar words with the differential of $A$ only.  "
 r"Kenzo: \texttt{vrtc-bar}."),
(V, "horizontal_bar_differential", r"The part of the differential that "
 r"comes from the product."),
(V, "bar_of_vertical", r"The bar construction on a given vertical bar "
 r"complex."),
(V, "bar", r"The bar construction of an algebra.  Kenzo: \texttt{bar}."),
(V, "bar_map", r"The vertical bar of a map."),
(V, "bar_homotopy", r"The vertical bar of a homotopy."),
(V, "bar_reduction", r"The vertical bar of a reduction."),
(V, "bar_equivalence", r"The vertical bar of an equivalence."),
(V, "bar_words", r"The bar words of degree $n$ on a basis.  Kenzo: "
 r"\texttt{bar-basis}."),
(V, "effective_vertical_bar", r"The vertical bar of an effective "
 r"complex."),
(V, "bar_bound", r"The bound of the bar perturbation."),
(V, "bar_efhm", r"The effective homology of a bar construction."),
]),
("classifying_spaces", r"""Classifying spaces $\Wbar G$
(Section~\ref{sec:classifying}).  Kenzo: \texttt{classifying-spaces.lisp},
\texttt{cs-twisted-products.lisp}, \texttt{cl-space-efhm.lisp}.""", [
(V, "normalize_gbar", r"The abstract simplex of a list "
 r"$[g_{n-1}; \dots; g_0]$.  Kenzo: \texttt{normalize-gbar}."),
(V, "gbar_list", r"The list of an abstract $n$-simplex of $\Wbar G$."),
(V, "classifying_simplicial_set", r"The simplicial set $\Wbar G$.  "
 r"Kenzo: \texttt{classifying-space}."),
(V, "classifying_group", r"$\Wbar G$ as an abelian simplicial group, "
 r"for $G$ abelian."),
(V, "universal_twisting", r"The twisting operator $\Wbar G \to G$.  "
 r"Kenzo: \texttt{smgr-fibration}."),
(V, "universal_contraction", r"The contraction of the chains of "
 r"$\Wbar G \times_\tau G$."),
(V, "bar_twisting_perturbation", r"The twisting perturbation of "
 r"$(C W \otimes C G) \otimes \mathrm{Bar}\, C G$."),
(V, "classifying_space", r"The space $\Wbar G$ of a reduced simplicial "
 r"group $G$ with the space of $G$.  Kenzo: "
 r"\texttt{classifying-space-efhm}."),
]),
("eilenberg_maclane_spaces", r"""Nerves of cyclic groups and the
Eilenberg--MacLane spaces (Chapter~\ref{ch:classifying}).  Kenzo:
\texttt{k-pi-n.lisp}.  The modulus $m$ is 0 for $\mathbb{Z}$.""", [
(V, "reduce_modulo", r"The representative in $[0, m)$, or the integer "
 r"itself for $m = 0$."),
(V, "nerve_simplex", r"The abstract simplex of a list of elements "
 r"(zeros give degeneracies)."),
(V, "nerve_list", r"The list of elements of an abstract $n$-simplex of "
 r"the nerve."),
(V, "nerve_group", r"The nerve $K(\mathbb{Z}/m, 1)$ as an abelian "
 r"simplicial group, $m \ge 0$.  Kenzo: \texttt{k-z-1}, \texttt{k-z2-1}."),
(V, "circle_reduction", r"The reduction of $C\,K(\mathbb{Z}, 1)$ to the "
 r"chains of $S^1$.  Kenzo: \texttt{kz1-rdct}."),
(V, "nerve_space", r"$K(\mathbb{Z}/m, 1)$ with its group."),
(V, "eilenberg_maclane_tower", r"$K(\mathbb{Z}/m, i)$ for "
 r"$i = 1, \dots, n$, with their groups."),
(V, "eilenberg_maclane_group_space", r"$K(\mathbb{Z}/m, n)$ with its "
 r"group, $m \ge 0$, $n \ge 1$."),
(V, "eilenberg_maclane_space", r"$K(\mathbb{Z}/m, n)$, $m \ge 0$, "
 r"$n \ge 1$.  "
 r"Kenzo: \texttt{k-z}, \texttt{k-z2}."),
]),
("cohomology", r"""Cochains and cohomology classes
(Section~\ref{sec:cohomology}).  Kenzo: \texttt{smith.lisp}
(\texttt{chml-clss}).""", [
(T, "cochain", r"\texttt{Coch (c, n, v)}: the integer-valued function "
 r"$v$ on the generators of $C_n$."),
(V, "evaluate_cochain", r"The value on a combination (0 in another "
 r"degree)."),
(V, "kernel_with_coordinates", r"A basis of the kernel of "
 r"$x \mapsto x A$ with dual coordinates."),
(V, "diagonalize_with_columns", r"The pivots of a diagonalization and "
 r"the column transformation modulo $m$."),
(V, "cohomology_class", r"A class $(m, c)$ that maps a cyclic summand "
 r"of $H_n$ onto $\mathbb{Z}/m$.  Kenzo: \texttt{chml-clss}."),
]),
("whitehead", r"""The Whitehead tower and homotopy groups
(Chapter~\ref{ch:homotopy}).  Kenzo: \texttt{whitehead.lisp},
\texttt{k-pi-n.lisp}.""", [
(V, "fundamental_simplex", r"The fundamental $n$-simplex of "
 r"$K(\mathbb{Z}/m, n)$ with a value $v \ne 0$."),
(V, "cocycle_simplex", r"The $d$-simplex of $K(\mathbb{Z}/m, n)$ of an "
 r"$n$-cocycle on $\Delta^d$.  Kenzo: \texttt{z-cocycle-gbar}."),
(V, "whitehead_twisting", r"The twisting operator "
 r"$X \to K(\mathbb{Z}/m, n-1)$ of an $n$-cocycle of $X$.  Kenzo: "
 r"\texttt{z-whitehead}, \texttt{z2-whitehead}."),
(V, "whitehead_fibration", r"The twisting operator that kills a cyclic "
 r"summand of $H_n(X)$, with the space $K(\mathbb{Z}/m, n-1)$."),
(V, "whitehead_stage", r"The next stage of the Whitehead tower."),
(V, "is_zero_group", r"Whether an abelian group is zero."),
(V, "homotopy_group", r"$\pi_k(X)$, $k \ge 2$, of a simply connected "
 r"space."),
]),
]
