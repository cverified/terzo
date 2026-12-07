(* ========================================================================= *)
(* Coalgebras (blueprint, section "M8", subsection "Coalgebras"): valid     *)
(* coalgebras, and the coalgebra of the chains of a simplicial set with     *)
(* the Alexander-Whitney diagonal (VALID_SIMPLICIAL_COALGEBRA).              *)
(* ========================================================================= *)

needs "proof/loop_groups.ml";;
needs "port/coalgebras.ml";;

type_invention_error := true;;
prioritize_int ();;

(* ------------------------------------------------------------------------- *)
(* Definition "Valid coalgebras".                                            *)
(* ------------------------------------------------------------------------- *)

(* Definition validcoalgebra, bp-m8.tex: the additive map of chains
   that sends a generator (a (x) b) (x) c,
   Tnpr (Deg k (Tnpr (Deg p a) (Deg q b))) (Deg r c), to a (x) (b (x)
   c), Tnpr (Deg p a) (Deg (q + r) (Tnpr (Deg q b) (Deg r c))), and the
   other generators to 0 *)
let tensor_assoc_frag = new_definition
  `tensor_assoc_frag =
     frag_extend (\t.
       match t with
         Tnpr (Deg k u) (Deg r c) ->
           (match u with
              Tnpr (Deg p a) (Deg q b) ->
                frag_of (Tnpr (Deg p a)
                           (Deg (q + r) (Tnpr (Deg q b) (Deg r c))))
            | _ -> frag_0)
       | _ -> frag_0)`;;

(* Definition validcoalgebra, bp-m8.tex: the comment of coalgebra,
   made precise: the coproduct dl is a chain
   map of degree 0 from c to c (x) c, and it is coassociative:
   (dl (x) 1) dl and (1 (x) dl) dl agree up to tensor_assoc_frag on the
   carriers, with dl (x) 1 and 1 (x) dl as tensor_maps makes them (from
   cc = tensor_product c c to tensor_product cc c and to tensor_product
   c cc).  The counit of the comment is not part of the predicate (as
   the unit of an algebra in valid_algebra); where it is used it is the
   base point *)
let valid_coalgebra = new_recursive_definition coalgebra_RECURSION
  `valid_coalgebra (Clgb c dl) <=>
     valid_complex c /\ valid_chain_map dl /\
     map_source dl = c /\ map_target dl = tensor_product c c /\
     (!n x. x IN group_carrier (FST (complex_of c) n)
            ==> tensor_assoc_frag
                  (map_frag (tensor_maps (tensor_product c c)
                               (tensor_product (tensor_product c c) c)
                               dl (identity_map c)) n
                     (map_frag dl n x)) =
                map_frag (tensor_maps (tensor_product c c)
                            (tensor_product c (tensor_product c c))
                            (identity_map c) dl) n
                  (map_frag dl n x))`;;

(* ------------------------------------------------------------------------- *)
(* Theorem "VALID_SIMPLICIAL_COALGEBRA".                                     *)
(* ------------------------------------------------------------------------- *)

(* Theorem simpcoalgebra (a), bp-m8.tex: for every abstract member a of X
   of dimension n, the coproduct of abstract_frag a is the sum over r of
   the tensors of the front face a . [0..r] and the back face a .
   [r..n], the evaluation tensor_eval of AW_n on (a, a) *)
let SIMPLICIAL_COPRODUCT_EVAL = prove
 (`!X n a.
     valid_simplicial_set X /\ abstract_member X n a
     ==> map_frag (coproduct (simplicial_coalgebra X (chains X))) n
           (abstract_frag a) =
         ITLIST (\r c. frag_add
                         (tensor_pair_frag r (n - r)
                            (abstract_action X n a
                              (identity_monotone r))
                            (abstract_action X n a
                               (list_init ((n - r) + &1) (\k. r + k))))
                         c)
                (list_init (n + &1) (\r. r)) frag_0 /\
         map_frag (coproduct (simplicial_coalgebra X (chains X))) n
           (abstract_frag a) =
         tensor_eval X X n n (aw_operator n) a a`,
  HOLE_TAC);;

(* Theorem simpcoalgebra (b), bp-m8.tex: simplicial_coalgebra X (chains
   X) is a valid coalgebra *)
let VALID_SIMPLICIAL_COALGEBRA = prove
 (`!x. valid_simplicial_set x
       ==> valid_coalgebra (simplicial_coalgebra x (chains x))`,
  HOLE_TAC);;

(* Theorem simpcoalgebra (c), bp-m8.tex: if X is reduced, with the
   generator * of degree 0, then for a generator x of degree n the terms
   of the coproduct of x with the left degree n are the one term x (x)
   *, and those with the left degree 0 the one term * (x) x; in
   particular the coproduct of * is * (x) * *)
let SIMPLICIAL_COPRODUCT_ENDS = prove
 (`!X n x.
     valid_simplicial_set X /\ reduced_simplicial_set X /\
     complex_member (chains X) n x
     ==> (!c p a q b.
            MEM (c,Tnpr (Deg p a) (Deg q b))
              (combination_terms
                 (apply_map_generator
                    (coproduct (simplicial_coalgebra X
                      (chains X))) n x))
            ==> (p = n ==> c = &1 /\ a = x /\ q = &0 /\
                           b = Gmsm (base_point X)) /\
                (p = &0 ==> c = &1 /\ a = Gmsm (base_point X) /\
                            q = n /\ b = x)) /\
         MEM (&1,Tnpr (Deg n x) (Deg (&0) (Gmsm (base_point X))))
           (combination_terms
              (apply_map_generator
                 (coproduct (simplicial_coalgebra X (chains X))) n x))
                   /\
         MEM (&1,Tnpr (Deg (&0) (Gmsm (base_point X))) (Deg n x))
           (combination_terms
              (apply_map_generator
                 (coproduct (simplicial_coalgebra X (chains X))) n x))
                   /\
         chain_of
           (apply_map_generator
              (coproduct (simplicial_coalgebra X (chains X))) (&0)
              (Gmsm (base_point X))) =
         frag_of (Tnpr (Deg (&0) (Gmsm (base_point X)))
                    (Deg (&0) (Gmsm (base_point X))))`,
  HOLE_TAC);;
