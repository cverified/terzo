(* ========================================================================= *)
(* The data (terzo-ocaml/src/datatypes.ml): degeneracy operators, simplices, *)
(* generators of chain complexes, combinations and abelian groups.           *)
(* Constructors are curried (rule 5).                                        *)
(* ========================================================================= *)

needs "port/integers.ml";;

(* Dgop [i1; ...; ik] with i1 > ... > ik >= 0 is the degeneracy operator
   s_i1 ... s_ik; Dgop [] is the identity.  Kenzo: dgop, a bit mask. *)
let degeneracy_INDUCT,degeneracy_RECURSION = define_type
  "degeneracy = Dgop (int list)";;

(* A non-degenerate simplex (Kenzo: gmsm) of dimension n:
   - Cell name: a named simplex of a finite simplicial set;
   - Vertices [v0; ...; vn], 0 <= v0 < ... < vn: a simplex of Delta;
   - Nerve [a1; ...; an]: a simplex of the nerve of a cyclic group;
   - Crpr x y: a simplex of a (twisted) Cartesian product;
   - Loop [(x1, e1); ...; (xk, ek)]: a reduced word of Kan's loop group;
   - Gbar [g(n-1); ...; g0]: a simplex of the classifying space W-bar G.
   Absm d x is the degeneracy operator d applied to the non-degenerate
   simplex x; every simplex of a simplicial set is uniquely of this
   form.  Kenzo: absm. *)
let simplex_INDUCT,simplex_RECURSION = define_type
  "simplex = Cell string | Vertices (int list) | Nerve (int list)
           | Crpr abstract_simplex abstract_simplex
           | Loop ((abstract_simplex#int)list)
           | Gbar (abstract_simplex list);
   abstract_simplex = Absm degeneracy simplex";;

(* A generator of a chain complex in degree n: Symbol name, Gmsm x (a
   non-degenerate simplex), Tnpr (Deg p a) (Deg q b) (a tensor), Con0 b
   and Con1 a (a cone), Bcnb b, Bcnc c, Bcnd d (a bicone), Abar (a bar
   word) and Allp (a cobar word).  Deg d g is the generator g of degree d
   of its own complex. *)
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
