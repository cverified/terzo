(* ========================================================================= *)
(* The functions of OCaml's library that the OCaml text of Terzo uses, with  *)
(* their OCaml meanings and indices in :int (rule 6 of section 2 of          *)
(* README.md).  Where HOL Light has the function under another name, the HOL *)
(* Light text uses that name directly:                                       *)
(*                                                                           *)
(*   List.map MAP, List.filter FILTER, List.exists EX, List.for_all ALL,     *)
(*   List.mem MEM, List.rev REVERSE, List.fold_right ITLIST, (@) APPEND,     *)
(*   (^) APPEND, snd SND, not ~, max int_max (also written max, the integer  *)
(*   instance of HOL Light's overloaded max), min int_min, List.tl TL,       *)
(*   List.combine ZIP, List.map2 MAP2, List.sort list_stable_sort (in OCaml  *)
(*   the two are the same function).                                         *)
(*                                                                           *)
(* The other dotted names become list_init, list_nth, and so on.            *)
(* ========================================================================= *)

needs "Library/grouptheory.ml";;

type_invention_error := true;;
prioritize_int ();;

(* ------------------------------------------------------------------------- *)
(* A tool: a recursive definition whose termination comes from a measure.    *)
(* measured_definition names meas tm proves the equations tm of a function   *)
(* (an existential statement ?f. ...) with                                   *)
(* prove_general_recursive_function_exists, discharges its termination       *)
(* condition with the measure meas (a function to :num of the tuple of the   *)
(* arguments), and introduces the constants names.                           *)
(* ------------------------------------------------------------------------- *)

(* num_of_int is strictly increasing on the nonnegative integers, for
   measures on integers *)
let NUM_OF_INT_LT = prove
 (`!a b. &0 <= a /\ a < b ==> num_of_int a < num_of_int b`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM INT_OF_NUM_LT] THEN
  SUBGOAL_THEN `&0 <= b` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[INT_OF_NUM_OF_INT]);;

let measured_definition names meas tm =
  let th = prove_general_recursive_function_exists tm in
  let th' = itlist (fun h th ->
    PROVE_HYP (prove(h,
      EXISTS_TAC meas THEN REWRITE_TAC[WF_MEASURE] THEN
      REWRITE_TAC[MEASURE; FORALL_PAIR_THM] THEN
      REPEAT STRIP_TAC THEN
      RULE_ASSUM_TAC(REWRITE_RULE[MEASURE; FORALL_PAIR_THM;
        LENGTH]) THEN
      ASM_REWRITE_TAC[LENGTH] THEN
      FIRST [ASM_ARITH_TAC;
             MATCH_MP_TAC NUM_OF_INT_LT THEN ASM_ARITH_TAC])) th)
    (hyp th) th in
  new_specification names th';;

(* ------------------------------------------------------------------------- *)
(* A tool: a tail-recursive definition, which needs no termination proof.   *)
(* ------------------------------------------------------------------------- *)

(* a function whose value at x is either its value at another point y or
   a value z that does not depend on it (tail recursion) exists, without
   any termination argument: where the recursion does not terminate the
   function has an unspecified value *)
let TAIL_RECURSION_EXISTS = prove
 (`!Phi:(A->B)->A->B.
     (!x. (?y. !f. Phi f x = f y) \/ (?z. !f. Phi f x = z))
     ==> ?f. !x. f x = Phi f x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\x. ?y. !f. (Phi:(A->B)->A->B) f x = f y`;
                 `\x. @y. !f. (Phi:(A->B)->A->B) f x = f y`;
                 `\x. @z. !f. (Phi:(A->B)->A->B) f x = z`]
                   WF_REC_TAIL) THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `f:A->B` THEN
  DISCH_TAC THEN X_GEN_TAC `x:A` THEN
  FIRST_ASSUM(fun th -> GEN_REWRITE_TAC LAND_CONV [th]) THEN
  REWRITE_TAC[] THEN COND_CASES_TAC THENL
   [FIRST_ASSUM(MP_TAC o SELECT_RULE) THEN MESON_TAC[];
    SUBGOAL_THEN `?z. !f. (Phi:(A->B)->A->B) f x = z` MP_TAC THENL
     [ASM_MESON_TAC[]; DISCH_THEN(MP_TAC o SELECT_RULE) THEN
       MESON_TAC[]]]);;

(* tail_recursive_definition names tm tac: tm is ?f. !x1 ... xn. f x1 ...
   xn = body, where every call of f in body is in tail position, and tac
   proves, for the arguments x1 ... xn, that body is either a call of
   (the function standing for) f or does not depend on it (typically by
   case splits and MESON_TAC[]); the constants are introduced by
   new_specification *)
let tail_recursive_definition names tm tac =
  let f,bod = dest_exists tm in
  let xs,eq = strip_forall bod in
  let rhs = rand eq in
  let tup = end_itlist (curry mk_pair) xs in
  let avoid = frees tm @ xs in
  let g = variant avoid (mk_var("g",
    mk_fun_ty (type_of tup) (type_of rhs))) in
  let y = variant avoid (mk_var("y",type_of tup))
  and z = variant avoid (mk_var("z",type_of rhs)) in
  let fc = list_mk_abs(xs,mk_comb(g,tup)) in
  let body = vsubst [fc,f] rhs in
  let phi = mk_abs(g,mk_gabs(tup,body)) in
  let norm t = rand(concl(TOP_DEPTH_CONV GEN_BETA_CONV t)) in
  let pre = norm (list_mk_forall(xs,
    mk_disj(mk_exists(y,mk_forall(g,mk_eq(body,mk_comb(g,y)))),
            mk_exists(z,mk_forall(g,mk_eq(body,z)))))) in
  let pre_th = prove(pre,tac) in
  let th = prove(tm,
    MP_TAC(ISPEC phi TAIL_RECURSION_EXISTS) THEN ANTS_TAC THENL
     [REWRITE_TAC[FORALL_PAIR_THM] THEN
      CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN
        MATCH_ACCEPT_TAC pre_th;
      DISCH_THEN(X_CHOOSE_TAC g) THEN EXISTS_TAC fc THEN
      REPEAT GEN_TAC THEN
        CONV_TAC(LAND_CONV(TOP_DEPTH_CONV BETA_CONV)) THEN
      FIRST_ASSUM(fun th -> GEN_REWRITE_TAC LAND_CONV [th]) THEN
      CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN REFL_TAC]) in
  new_specification names th;;

(* a match whose scrutinee is a constructor application, reduced to the
   branch that it takes *)
let CONSTRUCTOR_MATCH_CONV =
  let finish =
    REWRITE_CONV[PAIR_EQ; CONS_11; option_INJ; injectivity "list"] THENC
    TOP_DEPTH_CONV UNWIND_CONV THENC
    REWRITE_CONV[EXISTS_UNIQUE_REFL; SELECT_REFL; UNWIND_THM1;
                 UNWIND_THM2] in
  let constructor_headed e =
    let h,_ = strip_comb e in
    is_const h && mem (fst(dest_const h)) ["CONS";"NIL";"SOME";
      "NONE";","] in
  fun t ->
    match strip_comb t with
      (c,[e;_]) when is_const c && fst(dest_const c) = "_MATCH" &&
                     constructor_headed e ->
        (MATCH_CONV THENC TRY_CONV MATCH_CONV THENC finish) t
    | _ -> failwith "CONSTRUCTOR_MATCH_CONV";;

(* the side condition of tail_recursive_definition for a body that is a
   tree of let, match and if with the calls in tail position: an
   argument of a let, or a scrutinee of a match, that has no bound
   variables is generalized and split into its cases (pairs into their
   components, lists and options into their constructors), and the lets,
   matches and conditionals are reduced, until every branch is a call or
   a value *)
let TAIL_CASES_TAC =
  let reduce_conv =
    TOP_DEPTH_CONV (let_CONV ORELSEC CONSTRUCTOR_MATCH_CONV) in
  let is_pair_var x =
    let ty = type_of x in is_type ty && fst(dest_type ty) = "prod" in
  let SPLIT_PAIR_VARS_TAC (asl,w as gl) =
    let xs = filter is_pair_var (frees w) in
    if xs = [] then failwith "SPLIT_PAIR_VARS_TAC" else
    MAP_EVERY (fun x -> SPEC_TAC(x,x) THEN
      REWRITE_TAC[FORALL_PAIR_THM] THEN
                        REPEAT GEN_TAC) xs gl in
  let split_tac v =
    let ty = type_of v in
    let tyname = if is_type ty then fst(dest_type ty) else "" in
    if tyname = "prod" then
      REWRITE_TAC[FORALL_PAIR_THM] THEN REPEAT GEN_TAC
    else if tyname = "list" || tyname = "option" then
      GEN_TAC THEN STRUCT_CASES_TAC(ISPEC v (cases tyname)) THEN
      REPEAT SPLIT_PAIR_VARS_TAC
    else GEN_TAC in
  let splittable e =
    let ty = type_of e in
    is_type ty && mem (fst(dest_type ty)) ["prod";"list";"option"] in
  let candidate fvs t =
    match strip_comb t with
      (c,[e;_]) when is_const c && fst(dest_const c) = "_MATCH" ->
        subset (frees e) fvs && (not (is_var e) || splittable e)
    | (c,[_;e]) when is_const c && fst(dest_const c) = "LET" ->
        subset (frees e) fvs && (not (is_var e) || splittable e)
    | _ -> false in
  let scrutinee t =
    match strip_comb t with
      (c,[e;_]) when fst(dest_const c) = "_MATCH" -> e
    | (c,[_;e]) -> e
    | _ -> failwith "scrutinee" in
  let GEN_SCRUTINEE_TAC (asl,w as gl) =
    let fvs = frees w in
    let es = find_terms (candidate fvs) w in
    if es = [] then failwith "GEN_SCRUTINEE_TAC" else
    let e = scrutinee (hd es) in
    let v = variant (fvs @ variables w) (mk_var("v",type_of e)) in
    (SPEC_TAC(e,v) THEN split_tac v) gl in
  let step =
    CHANGED_TAC(CONV_TAC reduce_conv) ORELSE COND_CASES_TAC ORELSE
    GEN_SCRUTINEE_TAC in
  REPEAT GEN_TAC THEN REPEAT step THEN
  REWRITE_TAC[LET_END_DEF] THEN MESON_TAC[];;


(* ------------------------------------------------------------------------- *)
(* Int.compare and String.compare.                                           *)
(* ------------------------------------------------------------------------- *)

(* Int.compare: -1, 0 or 1 *)
let int_compare = new_definition
  `int_compare (a:int) b =
     if a < b then -- &1 else if a = b then &0 else &1`;;

(* the code of a character, 0 to 255: the first argument of ASCII is the
   most significant bit, as in mk_char of lists.ml *)
let char_code = new_recursive_definition char_RECURSION
  `char_code (ASCII b7 b6 b5 b4 b3 b2 b1 b0) =
     (if b7 then &128 else &0) + (if b6 then &64 else &0) +
     (if b5 then &32 else &0) + (if b4 then &16 else &0) +
     (if b3 then &8 else &0) + (if b2 then &4 else &0) +
     (if b1 then &2 else &0) + (if b0 then &1 else &0):int`;;

(* String.compare: lexicographic on the codes of the characters, a proper
   prefix first; by recursion on the first string *)
let string_compare = new_recursive_definition list_RECURSION
  `(string_compare [] m =
      (if m = [] then &0 else -- &1)) /\
   (string_compare (CONS c l) m =
      (if m = [] then &1
       else let k = int_compare (char_code c) (char_code (HD m)) in
            if ~(k = &0) then k else string_compare l (TL m)))`;;

(* ------------------------------------------------------------------------- *)
(* Lists.                                                                    *)
(* ------------------------------------------------------------------------- *)

(* List.length *)
let list_length = new_definition
  `list_length (l:A list) = &(LENGTH l):int`;;

(* the list [f 0; ...; f (k - 1)] for a number k *)
let list_init_num = new_recursive_definition num_RECURSION
  `(list_init_num 0 (f:int->A) = []) /\
   (list_init_num (SUC k) f = APPEND (list_init_num k f) [f (&k)])`;;

(* List.init n f = [f 0; ...; f (n - 1)]; OCaml raises Invalid_argument
   for n < 0, here it is the empty list *)
let list_init = new_definition
  `list_init (n:int) (f:int->A) =
     if n < &0 then [] else list_init_num (num_of_int n) f`;;

(* List.nth l n, the element at position n; OCaml raises an exception
   outside the list, here it is EL of an arbitrary position *)
let list_nth = new_definition
  `list_nth (l:A list) (n:int) = EL (num_of_int n) l`;;

(* List.nth_opt *)
let list_nth_opt = new_definition
  `list_nth_opt (l:A list) (n:int) =
     if &0 <= n /\ n < &(LENGTH l) then SOME (EL (num_of_int n) l)
     else NONE`;;

(* List.filteri, with the index of the first element given *)
let list_filteri_from = new_recursive_definition list_RECURSION
  `(list_filteri_from (k:int) (p:int->A->bool) [] = []) /\
   (list_filteri_from k p (CONS x l) =
      if p k x then CONS x (list_filteri_from (k + &1) p l)
      else list_filteri_from (k + &1) p l)`;;

(* List.filteri: the elements whose index and value satisfy p *)
let list_filteri = new_definition
  `list_filteri (p:int->A->bool) l = list_filteri_from (&0) p l`;;

(* List.mapi, with the index of the first element given *)
let list_mapi_from = new_recursive_definition list_RECURSION
  `(list_mapi_from (k:int) (f:int->A->B) [] = []) /\
   (list_mapi_from k f (CONS x l) =
      CONS (f k x) (list_mapi_from (k + &1) f l))`;;

(* List.mapi: [f 0 x0; f 1 x1; ...] *)
let list_mapi = new_definition
  `list_mapi (f:int->A->B) l = list_mapi_from (&0) f l`;;

(* List.find_opt: the first element that satisfies p *)
let list_find_opt = new_recursive_definition list_RECURSION
  `(list_find_opt (p:A->bool) [] = NONE) /\
   (list_find_opt p (CONS x l) =
      if p x then SOME x else list_find_opt p l)`;;

(* List.partition: the elements that satisfy p and those that do not,
   both in their order *)
let list_partition = new_definition
  `list_partition (p:A->bool) l = (FILTER p l,FILTER (\x. ~p x) l)`;;

(* List.assoc_opt: the value of the first pair with the key a *)
let list_assoc_opt = new_recursive_definition list_RECURSION
  `(list_assoc_opt (a:A) ([]:(A#B)list) = NONE) /\
   (list_assoc_opt a (CONS h l) =
      if FST h = a then SOME (SND h) else list_assoc_opt a l)`;;

(* List.remove_assoc: the list without its first pair with the key a *)
let list_remove_assoc = new_recursive_definition list_RECURSION
  `(list_remove_assoc (a:A) ([]:(A#B)list) = []) /\
   (list_remove_assoc a (CONS h l) =
      if FST h = a then l else CONS h (list_remove_assoc a l))`;;

(* List.mem_assoc: whether the list has a pair with the key a *)
let list_mem_assoc = new_definition
  `list_mem_assoc (a:A) (l:(A#B)list) <=> EX (\h. FST h = a) l`;;

(* List.filter_map *)
let list_filter_map = new_recursive_definition list_RECURSION
  `(list_filter_map (f:A->B option) [] = []) /\
   (list_filter_map f (CONS x l) =
      match f x with
        SOME y -> CONS y (list_filter_map f l)
      | NONE -> list_filter_map f l)`;;

(* List.concat: the concatenation of a list of lists *)
let list_concat = new_recursive_definition list_RECURSION
  `(list_concat ([]:(A list)list) = []) /\
   (list_concat (CONS l ls) = APPEND l (list_concat ls))`;;

(* List.concat_map *)
let list_concat_map = new_recursive_definition list_RECURSION
  `(list_concat_map (f:A->B list) [] = []) /\
   (list_concat_map f (CONS x l) = APPEND (f x)
     (list_concat_map f l))`;;

(* List.fold_left f a [x1; ...; xn] = f (... (f a x1) ...) xn *)
let list_fold_left = new_recursive_definition list_RECURSION
  `(list_fold_left (f:B->A->B) a [] = a) /\
   (list_fold_left f a (CONS x l) = list_fold_left f (f a x) l)`;;

(* List.rev_append l m = REVERSE l followed by m *)
let list_rev_append = new_definition
  `list_rev_append (l:A list) m = APPEND (REVERSE l) m`;;

(* List.rev_map f l = REVERSE (MAP f l) *)
let list_rev_map = new_definition
  `list_rev_map (f:A->B) l = REVERSE (MAP f l)`;;

(* the insertion of x into a list sorted by cmp, after the elements that
   compare equal to it *)
let insert_sorted = new_recursive_definition list_RECURSION
  `(insert_sorted (cmp:A->A->int) x [] = [x]) /\
   (insert_sorted cmp x (CONS y l) =
      if cmp x y < &0 then CONS x (CONS y l)
      else CONS y (insert_sorted cmp x l))`;;

(* List.stable_sort: a stable sort is determined by its specification
   (Remark "Sorting" of the blueprint), so it is insertion sort here *)
let list_stable_sort = new_definition
  `list_stable_sort (cmp:A->A->int) l =
     list_fold_left (\s x. insert_sorted cmp x s) [] l`;;

(* the list without the elements that compare equal to the one after
   them *)
let remove_adjacent = new_recursive_definition list_RECURSION
  `(remove_adjacent (cmp:A->A->int) [] = []) /\
   (remove_adjacent cmp (CONS x l) =
      if ~(l = []) /\ cmp x (HD l) = &0 then remove_adjacent cmp l
      else CONS x (remove_adjacent cmp l))`;;

(* List.sort_uniq: sorted, and of the elements that compare equal only
   one *)
let list_sort_uniq = new_definition
  `list_sort_uniq (cmp:A->A->int) l =
     remove_adjacent cmp (list_stable_sort cmp l)`;;

(* ------------------------------------------------------------------------- *)
(* string_of_int.                                                            *)
(* ------------------------------------------------------------------------- *)

(* the decimal digits of a number, the empty string for 0 *)
let digits_of_num = define
  `digits_of_num n =
     if n = 0 then []
     else APPEND (digits_of_num (n DIV 10)) [EL (n MOD 10)
       "0123456789"]`;;

(* string_of_int: the decimal digits, with a minus sign *)
let string_of_int = new_definition
  `string_of_int (n:int) =
     if n = &0 then "0"
     else if n < &0 then APPEND "-" (digits_of_num (num_of_int (--n)))
     else digits_of_num (num_of_int n)`;;
