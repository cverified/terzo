(* ========================================================================= *)
(* The Eilenberg-MacLane spaces K(Z, n) and K(Z/m, n): K(pi, 1) as the      *)
(* nerve of the cyclic group pi, an abelian simplicial group, and           *)
(* K(pi, n + 1) = W-bar K(pi, n).  K(Z, 1) has the effective homology of    *)
(* the circle (terzo-ocaml/src/eilenberg_maclane_spaces.ml).  Kenzo:        *)
(* k-pi-n.lisp.                                                              *)
(*                                                                           *)
(* The modulus m is 0 for Z.  An n-simplex of the nerve is a list            *)
(* [a1; ...; an] of elements of pi (bar notation), with                      *)
(*   d_0 [a1; ...; an] = [a2; ...; an],                                      *)
(*   d_i [a1; ...; an] = [a1; ...; ai + a(i+1); ...; an]   (0 < i < n),      *)
(*   d_n [a1; ...; an] = [a1; ...; a(n-1)],                                  *)
(*   s_i [a1; ...; an] = [a1; ...; ai; 0; a(i+1); ...; an];                  *)
(* the non-degenerate ones are the Nerve lists without zeros, and the       *)
(* group law is the componentwise sum.                                       *)
(* ========================================================================= *)

needs "port/classifying_spaces.ml";;
needs "port/finite_simplicial_sets.ml";;

(* the representative in [0, m) of an integer modulo m (m > 0), or the
   integer itself for m = 0 *)
let reduce_modulo = new_definition
  `reduce_modulo m a =
     if m = &0 then a
     else
       let r = remainder_int a m in
       if r < &0 then add_int r m else r`;;

(* the abstract simplex of a list of elements: the zeros at the
   (0-based) positions j are the degeneracy indices j.  Kenzo:
   z-bar-absm *)
let nerve_simplex = new_definition
  `nerve_simplex l =
     let zeros =
       list_filter_map (\(j,a). if a = &0 then SOME j else NONE)
         (list_mapi (\j a. (j,a)) l) in
     Absm (Dgop (REVERSE zeros)) (Nerve (FILTER (\a. ~(a = &0)) l))`;;

(* the loop of nerve_list over the positions j, j + 1, ..., n - 1: a
   zero at the positions in k, and otherwise the next element of l.  By
   recursion on n - j.  When l is too short (OCaml raises
   Invalid_argument) the rest is the empty list *)
let nerve_list_loop = measured_definition ["nerve_list_loop"]
  `MEASURE (\(n:int,k:int list,j:int,l:int list). num_of_int (n - j))`
  `?nerve_list_loop.
   !n k j l.
     nerve_list_loop n k j l =
       if j >= n then []
       else if MEM j k then CONS (&0) (nerve_list_loop n k (j + &1) l)
       else
         match l with
           CONS a l' -> CONS a (nerve_list_loop n k (j + &1) l')
         | [] -> []`;;

(* the list of elements of an abstract n-simplex of the nerve (for a
   simplex that is not a Nerve, OCaml raises Invalid_argument; here the
   empty list).  Kenzo: z-absm-bar *)
let nerve_list = new_definition
  `nerve_list n a =
     match a with
       Absm (Dgop k) x ->
         match x with
           Nerve l -> nerve_list_loop n k (&0) l
         | _ -> []`;;

(* the list l, which starts at position j, with the elements of the
   positions i - 1 and i added modulo m.  By recursion on l *)
let nerve_merge = new_recursive_definition list_RECURSION
  `(nerve_merge m i j [] = []) /\
   (nerve_merge m i j (CONS a l') =
      match l' with
        CONS b l'' ->
          if j = i - &1 then CONS (reduce_modulo m (add_int a b)) l''
          else CONS a (nerve_merge m i (j + &1) l')
      | [] -> CONS a (nerve_merge m i (j + &1) l'))`;;

(* the nerve K(pi, 1) of the cyclic group pi = Z/m (Z for m = 0, m >= 0),
   as an abelian simplicial group.  For m < 0, where OCaml raises
   Invalid_argument, the same expression.  The face of a simplex that
   is not a Nerve (OCaml raises Invalid_argument) is the simplex itself,
   as an abstract simplex.  Kenzo: k-z-1, k-z2-1 *)
let nerve_group = new_definition
  `nerve_group m =
     let member = \n x.
       match x with
         Nerve l ->
           list_length l = n /\
           ALL (\a. ~(a = &0) /\ (m = &0 \/ (&0 < a /\ a < m))) l
       | _ -> F in
     let nerve_face = \i n x.
       match x with
         Nerve l ->
           if i = &0 then nerve_simplex (TL l)
           else if i = n then
             nerve_simplex (list_filteri (\j y. j < n - &1) l)
           else nerve_simplex (nerve_merge m i (&0) l)
       | _ -> Absm (Dgop []) x in
     let x = simplicial_set member (Nerve []) nerve_face in
     let pr = \n a b.
       nerve_simplex
         (MAP2 (\u v. reduce_modulo m (add_int u v))
            (nerve_list n a) (nerve_list n b)) in
     let iv = \n a.
       nerve_simplex
         (MAP (\u. reduce_modulo m (negate_int u)) (nerve_list n a)) in
     Sab (simplicial_group x pr iv)`;;

(* the reduction of C K(Z, 1) to the chains of the circle S^1 (Cell "*"
   and Cell "s1"): f [a] = a s1, g s1 = [1], and
     h [k | w] = - sum_(0 < i < k) [1 | i | w]    (k > 0),
     h [k | w] = sum_(k <= i < 0) [1 | i | w]     (k < 0).
   Kenzo: kz1-rdct *)
let circle_reduction = new_definition
  `circle_reduction ckz circle =
     let f =
       map_on_generators ckz circle (&0) (\n x.
         if n = &0 then generator_combination (&0) (Gmsm (Cell "*"))
         else if n = &1 then
           (match x with
              Gmsm (Nerve [a]) ->
                scale_combination a
                  (generator_combination (&1) (Gmsm (Cell "s1")))
            | _ -> zero_combination n)
         else zero_combination n) in
     let g =
       map_on_generators circle ckz (&0) (\n x.
         if n = &0 then generator_combination (&0) (Gmsm (Nerve []))
         else if n = &1 then
           generator_combination (&1) (Gmsm (Nerve [&1]))
         else zero_combination n) in
     let h =
       map_on_generators ckz ckz (&1) (\n x.
         match x with
           Gmsm (Nerve (CONS k w)) ->
             combination_of_terms (n + &1)
               (if k > &0 then
                  list_init (k - &1) (\j.
                    (-- &1,Gmsm (Nerve (CONS (&1) (CONS (j + &1) w)))))
                else
                  list_init (--k) (\j.
                    (&1,Gmsm (Nerve (CONS (&1) (CONS (k + j) w))))))
         | _ -> zero_combination (n + &1)) in
     reduction ckz circle f g h`;;

(* the lists of n nonzero elements of Z/m, m > 0: the (m - 1)^n
   non-degenerate n-simplices of the nerve (for n >= 0; [[]] for
   n < 0, so that the recursion ends).  By recursion on n *)
let nerve_lists = measured_definition ["nerve_lists"]
  `MEASURE (\(m:int,n:int). num_of_int n)`
  `?nerve_lists.
   !m n. nerve_lists m n =
     if n <= &0 then [[]]
     else
       list_concat_map (\l. list_init (m - &1) (\a. CONS (a + &1) l))
         (nerve_lists m (n - &1))`;;

(* the space K(Z/m, 1) (K(Z, 1) for m = 0) and its group: for m = 0 with
   the effective homology of the circle, for m > 0 effective, with the
   (m - 1)^n lists of nonzero elements as basis in dimension n.
   Kenzo: k-z-1 with kz1-efhm, k-z2-1 (r-proj-space) *)
let nerve_space = new_definition
  `nerve_space m =
     let ag = nerve_group m in
     match ag with
       Sab g ->
         let x = group_simplicial_set g in
         if m = &0 then
           let ckz = chains x in
           let circle = space_chains (sphere (&1)) in
           let ecircle = efhm_effective (space_efhm (sphere (&1))) in
           (ag,
            Space x (Efhm (equivalence_of_reduction
                             (circle_reduction ckz circle))
                          ecircle))
         else
           (ag,
            effective_space x (\n.
              if n < &0 then []
              else sort_simplices
                     (MAP (\l. Nerve l) (nerve_lists m n))))`;;

(* the Eilenberg-MacLane spaces K(Z/m, 1), ..., K(Z/m, n) (K(Z, i) for
   m = 0), n >= 1, with their abelian simplicial groups: iterated
   classifying spaces of the nerve.  By recursion on n.  For n < 1
   (OCaml raises Invalid_argument) it is the empty list.  Kenzo: k-z,
   k-z2 *)
let eilenberg_maclane_tower = measured_definition
  ["eilenberg_maclane_tower"]
  `MEASURE (\(m:int,n:int). num_of_int n)`
  `?eilenberg_maclane_tower.
   !m n. eilenberg_maclane_tower m n =
     if n < &1 then []
     else if n = &1 then [nerve_space m]
     else
       let tower = eilenberg_maclane_tower m (n - &1) in
       match list_nth tower (n - &2) with
         (Sab g,s) ->
           APPEND tower
             [(classifying_group (Sab g),classifying_space g s)]`;;

(* the space K(Z/m, n) with its group (m >= 0, n >= 1; otherwise OCaml
   raises Invalid_argument, and here the value is the same expression) *)
let eilenberg_maclane_group_space = new_definition
  `eilenberg_maclane_group_space m n =
     list_nth (eilenberg_maclane_tower m n) (n - &1)`;;

(* the space K(Z/m, n) (K(Z, n) for m = 0; m >= 0, n >= 1, otherwise
   OCaml raises Invalid_argument, and here the value is the same
   expression) *)
let eilenberg_maclane_space = new_definition
  `eilenberg_maclane_space m n =
   SND (eilenberg_maclane_group_space m n)`;;
