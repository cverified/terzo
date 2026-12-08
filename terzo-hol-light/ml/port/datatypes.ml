(* ========================================================================= *)
(* The data (terzo-ocaml/src/datatypes.ml): degeneracy operators, simplices, *)
(* generators of chain complexes, combinations and abelian groups.           *)
(* Constructors are curried (rule 5).                                        *)
(* ========================================================================= *)

needs "port/integers.ml";;

(* Dgop [i1; ...; ik] with i1 > ... > ik >= 0 is the degeneracy operator
   s_i1 ... s_ik; Dgop [] is the identity.  Every composite of
   degeneracy operators has exactly one such normal form.  The set
   {i1, ..., ik} is the set of the j such that a simplex Absm (Dgop l) x
   is in the image of s_j.  Kenzo: dgop, a bit mask. *)
let degeneracy_INDUCT,degeneracy_RECURSION = define_type
  "degeneracy = Dgop (int list)";;

(* A non-degenerate simplex (Kenzo: gmsm, geometric simplex) of
   dimension n:
   - Cell name: a named simplex of a finite simplicial set, given by a
     table of its simplices and their faces (spheres, Moore spaces);
   - Vertices [v0; ...; vn], 0 <= v0 < ... < vn: a simplex of Delta;
   - Nerve [a1; ...; an]: the simplex [a1 | ... | an] of the nerve of a
     cyclic group (Z or Z/m), all ai nonzero (and 0 < ai < m for Z/m);
   - Crpr x y: a simplex of a Cartesian or twisted Cartesian product,
     x and y abstract n-simplices whose degeneracies have no index in
     common;
   - Loop [(x1, e1); ...; (xk, ek)]: the reduced word x1^e1 ... xk^ek of
     Kan's loop group G X, the letters abstract (n+1)-simplices of X that
     are not in the image of s_n, the exponents nonzero, consecutive
     letters different, and no index common to the degeneracies of all
     letters;
   - Gbar [g(n-1); ...; g0]: a simplex of the classifying space W-bar G,
     gi an abstract i-simplex of the simplicial group G, the whole
     non-degenerate.
   Absm d x is the degeneracy operator d applied to the non-degenerate
   simplex x; every simplex of a simplicial set is uniquely of this form.
   Its dimension is the dimension of x plus the length of d.  Kenzo:
   absm. *)
let simplex_INDUCT,simplex_RECURSION = define_type
  "simplex = Cell string | Vertices (int list) | Nerve (int list)
           | Crpr abstract_simplex abstract_simplex
           | Loop ((abstract_simplex#int)list)
           | Gbar (abstract_simplex list);
   abstract_simplex = Absm degeneracy simplex";;

(* A generator of a chain complex in degree n:
   - Symbol name: a generator of a chain complex given directly;
   - Gmsm x: the non-degenerate n-simplex x as a generator of the
     normalized chain complex of its simplicial set;
   - Tnpr (Deg p a) (Deg q b): the tensor a (x) b, p + q = n;
   - Con0 b, Con1 a: in the cone B_n + A_(n-1) of f : A -> B, b in B_n
     and a in A_(n-1);
   - Bcnb b, Bcnc c, Bcnd d: in the bicone B_n + C_(n+1) + D_n of
     B -> C <- D;
   - Abar [Deg d1 a1; ...; Deg dk ak]: the bar word [a1 | ... | ak],
     di >= 1, n = (d1 + 1) + ... + (dk + 1);
   - Allp [Deg d1 c1; ...; Deg dk ck]: the cobar word, di >= 1 (di >= 2
     for the chains of a simplicial set without 1-simplices),
     n = (d1 - 1) + ... + (dk - 1).
   Deg d g is the generator g of degree d of its own complex. *)
let generator_INDUCT,generator_RECURSION = define_type
  "generator = Symbol string | Gmsm simplex
             | Tnpr graded_generator graded_generator
             | Con0 generator | Con1 generator
             | Bcnb generator | Bcnc generator | Bcnd generator
             | Abar (graded_generator list)
             | Allp (graded_generator list);
   graded_generator = Deg int generator";;

(* Cmbn n terms is an element of C_n: the terms are pairs of a nonzero
   coefficient and a generator, strictly increasing in the canonical
   order of the generators.  Kenzo: cmbn. *)
let combination_INDUCT,combination_RECURSION = define_type
  "combination = Cmbn int ((int#generator)list)";;

(* Ab r [t1; ...; tk] is the abelian group Z^r + Z/t1 + ... + Z/tk, with
   1 < t1 | t2 | ... | tk (the invariant factors) *)
let abelian_group_INDUCT,abelian_group_RECURSION = define_type
  "abelian_group = Ab int (int list)";;
