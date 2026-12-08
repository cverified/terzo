(* ========================================================================= *)
(* The fibrations of the Whitehead tower and the homotopy groups of simply  *)
(* connected spaces with effective homology                                 *)
(* (terzo-ocaml/src/whitehead.ml).  Kenzo: whitehead.lisp, k-pi-n.lisp     *)
(* (gmsm-cocycle, z-cocycle-gbar, z-cocycle-gbar-head and the Z/2           *)
(* versions).                                                                *)
(*                                                                           *)
(* A d-simplex of K(pi, n) = W-bar K(pi, n - 1) is determined by a          *)
(* normalized n-cocycle on the standard simplex Delta^d with values in pi,  *)
(* and the cocycle by its values on the n-faces whose first two vertices    *)
(* are consecutive (Kenzo's "interesting faces").  Faces of Delta^d are     *)
(* increasing lists of vertices.  The two memoizers are left out (rule 2).  *)
(* ========================================================================= *)

needs "port/eilenberg_maclane_spaces.ml";;
needs "port/twisted_products.ml";;
needs "port/cohomology.ml";;

(* the fundamental n-simplex of K(Z/m, n) (n >= 1) with the value v
   (v <> 0): [v] for n = 1, and otherwise the list of the fundamental
   (n-1)-simplex followed by the units.  By recursion on n.  Kenzo:
   z-fundamental-gmsm, z2-fundamental-gmsm *)
let fundamental_simplex = measured_definition ["fundamental_simplex"]
  `MEASURE (\(n:int,v:int). num_of_int n)`
  `?fundamental_simplex.
   !n v. fundamental_simplex n v =
     if n <= &1 then Nerve [v]
     else
       let base = if n = &2 then Nerve [] else Gbar [] in
       Gbar (CONS (Absm (Dgop []) (fundamental_simplex (n - &1) v))
               (list_init (n - &1) (\i.
                  let k = (n - &2) - i in
                  Absm (Dgop (list_init k (\t.
                    (k - &1) - t))) base)))`;;

(* the (n-1)-cocycle on Delta^(d-1) that gives the first element of the
   list of the simplex of the n-cocycle c on Delta^d:
   c2 s = c (s @ [d]) when d - 1 is in s, and
   c2 s = c (s @ [d]) - c (s @ [d - 1]) otherwise *)
let head_cocycle = new_definition
  `head_cocycle m d (c:int list->int) s =
     let up = c (APPEND s [d]) in
     if MEM (d - &1) s then up
     else reduce_modulo m (subtract_int up (c (APPEND s [d - &1])))`;;

(* the d-simplex of K(Z/m, n) (1 <= n <= d) of the n-cocycle c on
   Delta^d, given on the faces whose first two vertices are consecutive;
   grp i (group in the OCaml text: group is a constant here) is the
   simplicial group K(Z/m, i).  By recursion on d.  For
   n < 1 or d < n (OCaml raises Invalid_argument) it is the base point
   Absm (Dgop []) (Gbar []).  Kenzo: z-cocycle-gbar, z2-cocycle-gbar *)
let cocycle_simplex = measured_definition ["cocycle_simplex"]
  `MEASURE (\(grp:int->simplicial_group,m:int,n:int,d:int,
              c:int list->int). num_of_int d)`
  `?cocycle_simplex.
   !grp m n d c.
     cocycle_simplex grp m n d c =
     if n < &1 \/ d < n then Absm (Dgop []) (Gbar [])
     else if n = &1 then
       nerve_simplex
         (list_init d (\j. reduce_modulo m (c [j; j + &1])))
     else if n = d then
       let v = reduce_modulo m (c (list_init (d + &1) (\i. i))) in
       if v = &0 then Absm (Dgop (list_init d (\k.
         (d - &1) - k))) (Gbar [])
       else Absm (Dgop []) (fundamental_simplex n v)
     else
       let g = grp (n - &1) in
       let head =
         cocycle_simplex grp m (n - &1) (d - &1) (head_cocycle m d c) in
       let tail = cocycle_simplex grp m n (d - &1) c in
       normalize_gbar g (CONS head (gbar_list g (d - &1) tail))`;;

(* the first element of the list of the d-simplex of K(Z/m, n) (n >= 2)
   of the n-cocycle c on Delta^d, an abstract (d-1)-simplex of
   K(Z/m, n - 1).  Kenzo: z-cocycle-gbar-head, z2-cocycle-gbar-head *)
let cocycle_head = new_definition
  `cocycle_head grp m n d (c:int list->int) =
     if n = d then
       let v = reduce_modulo m (c (list_init (d + &1) (\i. i))) in
       if v = &0 then simplicial_unit (grp (n - &1)) (d - &1)
       else Absm (Dgop []) (fundamental_simplex (d - &1) v)
     else cocycle_simplex grp m (n - &1) (d - &1)
       (head_cocycle m d c)`;;

(* the face of an abstract d-simplex of x with the given vertices: the
   other vertices are removed from the highest down, so that the face
   index of a vertex is the vertex *)
let simplex_face = new_definition
  `simplex_face x d a vertices =
     let missing =
       FILTER (\v. ~MEM v vertices) (list_init (d + &1) (\k. d - k)) in
     FST (list_fold_left (\(a,k) v. (abstract_face x v k a,k - &1))
            (a,d) missing)`;;

(* the twisting operator X -> K(Z/m, n - 1) of the cohomology class of
   the n-cocycle c of X with values in Z/m (n >= 2): tau x is the first
   element of the list of the simplex of K(Z/m, n) of the cocycle
   induced on the simplex x (the values of c on its faces), and the unit
   in dimensions below n.  Kenzo: z-whitehead, z2-whitehead *)
let whitehead_twisting = new_definition
  `whitehead_twisting x grp m n (c:simplex->int) =
     let g = grp (n - &1) in
     Twist x g (\d s.
       if d < n then simplicial_unit g (d - &1)
       else
         cocycle_head grp m n d (\vertices.
           match simplex_face x d (Absm (Dgop []) s) vertices with
             Absm (Dgop []) y -> c y
           | Absm (Dgop (CONS i l)) y -> &0))`;;

(* the fibration of the Whitehead tower that kills a cyclic summand of
   the first nonzero homology group H_n(X) in positive degrees of a
   space X (n >= 2; X is (n - 1)-connected, so that H_n(X) = pi_n(X)):
   a cyclic summand Z/m of H_n(X) (Z for m = 0) is given by a cohomology
   class, and its cocycle on X, c (rf (lg x)) with the reductions of the
   effective homology of X, gives the twisting operator
   X -> K(Z/m, n - 1).  Returns the twisting operator and the space
   K(Z/m, n - 1) (n >= 2).  Kenzo: chml-clss, z-whitehead,
   z2-whitehead *)
let whitehead_fibration = new_definition
  `whitehead_fibration sx n =
     match sx with
       Space x (Efhm (Hmeq l r) b) ->
         let (m,coch) = cohomology_class b n in
         let tower = eilenberg_maclane_tower m (n - &1) in
         let grp = \i. match list_nth tower (i - &1) with
                           (Sab g,s) -> g in
         let (ag,kspace) = list_nth tower (n - &2) in
         let lg = reduction_g l in
         let rf = reduction_f r in
         let c =
           \y. evaluate_cochain coch
                 (apply_map rf (apply_map_generator lg n (Gmsm y))) in
         (whitehead_twisting x grp m n c,kspace)`;;

(* the next stage of the Whitehead tower: the total space
   X x_tau K(Z/m, n - 1) of the fibration of whitehead_fibration, which
   has the homotopy groups of X except that the summand Z/m of
   pi_n(X) is killed.  Kenzo: fibration-total *)
let whitehead_stage = new_definition
  `whitehead_stage sx n =
     let (tau,kspace) = whitehead_fibration sx n in
     fibration_total_space tau sx kspace`;;

(* whether an abelian group is zero *)
let is_zero_group = new_recursive_definition abelian_group_RECURSION
  `is_zero_group (Ab r t) <=> r = &0 /\ t = []`;;

(* the climb of homotopy_group up to degree k: from the given stage, in
   degree j, the stage is replaced by its next stage in degree j as long
   as H_j is not zero, and then j goes up, until j = k.  Termination (for
   a simply connected stage): in each degree j, every stage lowers (rank
   of H_j, order of the torsion of H_j) lexicographically; the recursion
   is a tail call, so the function exists without that proof (which is
   not given: TERZO_HOMOTOPY_GROUP has the climb as a hypothesis) *)
let whitehead_climb = tail_recursive_definition ["whitehead_climb"]
  `?whitehead_climb.
   !k stage j.
     whitehead_climb k stage j =
     if j >= k then stage
     else if is_zero_group (space_homology stage j) then
       whitehead_climb k stage (j + &1)
     else whitehead_climb k (whitehead_stage stage j) j`
  (REPEAT GEN_TAC THEN REPEAT COND_CASES_TAC THEN MESON_TAC[]);;

(* the homotopy group pi_k(X) (k >= 2) of a simply connected space X
   with effective homology: the Whitehead tower is climbed, killing the
   homology in degrees 2, ..., k - 1 one cyclic summand at a time, and
   then pi_k(X) = H_k of the stage reached (Hurewicz).  That X is simply
   connected is a hypothesis; the necessary conditions H_0(X) = Z (X is
   connected: otherwise the climb need not end) and H_1(X) = 0 are
   checked (OCaml raises Invalid_argument otherwise, and for k < 2; here
   the group is then Ab 0 []).  Termination: in each degree j, every
   stage lowers (rank of H_j, order of the torsion of H_j)
   lexicographically.  Kenzo: the procedure of the handbook, chapter
   "Homotopy groups" *)
let homotopy_group = new_definition
  `homotopy_group sx k =
     if k < &2 then Ab (&0) []
     else if ~equal_abelian_group (space_homology sx (&0)) (Ab (&1) [])
     then Ab (&0) []
     else if ~is_zero_group (space_homology sx (&1)) then Ab (&0) []
     else space_homology (whitehead_climb k sx (&2)) k`;;
