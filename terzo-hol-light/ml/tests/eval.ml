(* ========================================================================= *)
(* Evaluation of the definitions of the port in the logic, by call-by-value *)
(* reduction (Compute.CBV_CONV of compute.ml): terzo_eval tm proves         *)
(* |- tm = v with v the value of the closed term tm.                         *)
(* ========================================================================= *)

needs "port/elementary_complexes.ml";;
needs "port/simplicial_complexes.ml";;
needs "port/cones.ml";;
needs "port/bicones.ml";;
needs "port/tensor_products.ml";;
needs "port/twisted_products.ml";;
needs "port/eilenberg_maclane_spaces.ml";;
needs "port/loop_spaces.ml";;
needs "port/whitehead.ml";;
needs "tests/definitions.ml";;

(* arithmetic on integer and natural number literals *)
let terzo_arith_convs =
  [`(+):int->int->int`,2,INT_ADD_CONV; `(-):int->int->int`,2,INT_SUB_CONV;
   `( * ):int->int->int`,2,INT_MUL_CONV; `(div):int->int->int`,2,INT_DIV_CONV;
   `(rem):int->int->int`,2,INT_REM_CONV;
   `abs:int->int`,1,INT_ABS_CONV; `(<):int->int->bool`,2,INT_LT_CONV;
   `(<=):int->int->bool`,2,INT_LE_CONV; `(>):int->int->bool`,2,INT_GT_CONV;
   `(>=):int->int->bool`,2,INT_GE_CONV; `(--):int->int`,1,INT_NEG_CONV;
   `int_max:int->int->int`,2,INT_MAX_CONV;
   `int_min:int->int->int`,2,INT_MIN_CONV;
   `(+):num->num->num`,2,NUM_ADD_CONV; `(-):num->num->num`,2,NUM_SUB_CONV;
   `( * ):num->num->num`,2,NUM_MULT_CONV; `(DIV):num->num->num`,2,NUM_DIV_CONV;
   `(MOD):num->num->num`,2,NUM_MOD_CONV; `(<):num->num->bool`,2,NUM_LT_CONV;
   `(<=):num->num->bool`,2,NUM_LE_CONV; `SUC`,1,NUM_SUC_CONV;
   `num_of_int`,1,
   (fun tm -> let n = rand tm in
              if is_intconst n && is_numeral (rand n)
              then SPEC (rand n) NUM_OF_INT_OF_NUM else fail())];;

(* a function on numerals defined by recursion on 0 and SUC: the clause
   for 0 or, after num_CONV, the clause for SUC *)
let terzo_num_recursion_conv th tm =
  let eq0,eqs = CONJ_PAIR th in
  let rec arg t = if is_comb t then
                    (match strip_comb t with
                       f,a::_ -> a | _ -> fail()) else fail() in
  let n = arg tm in
  if n = `0` then REWR_CONV eq0 tm
  else let th1 = num_CONV n in
       (PATH_CONV "lr" (K th1) THENC REWR_CONV eqs) tm;;

(* match expressions on values.  The conversions of the library for match
   rewrite the whole expression, and the right-hand sides of its clauses
   can be large (closures of chain complexes and simplicial sets).  So the
   conversion runs on a copy in which each right-hand side is a variable
   applied to the variables of its pattern, and the result is instantiated
   by higher-order matching (PART_MATCH), which beta-reduces only there *)
let terzo_library_match_conv tm =
  tryfind (fun (_,(_,c)) -> c tm) (basic_convs());;

let terzo_generic_clause c =
  let yz,body = strip_abs c in
  let vars,pat = strip_exists body in
  let p,args = strip_comb pat in
  let geq,rz = strip_comb (last args) in
  let rhs,z = hd rz,last rz in
  let r = genvar (itlist (mk_fun_ty o type_of) vars (type_of rhs)) in
  let args' = butlast args @ [list_mk_comb(geq,[list_mk_comb(r,vars);z])] in
  list_mk_abs(yz,list_mk_exists(vars,list_mk_comb(p,args')));;

let rec terzo_generic_clauses tm =
  match tm with
    Comb(Comb(Const("_SEQPATTERN",_) as sp,c),rest) ->
      mk_comb(mk_comb(sp,terzo_generic_clause c),terzo_generic_clauses rest)
  | _ -> terzo_generic_clause tm;;

let terzo_match_conv tm =
  let f,args = strip_comb tm in
  let g = match f,args with
      Const("_MATCH",_),[x;cl] -> mk_comb(mk_comb(f,x),terzo_generic_clauses cl)
    | Const("_FUNCTION",_),[cl;x] ->
        mk_comb(mk_comb(f,terzo_generic_clauses cl),x)
    | _ -> failwith "terzo_match_conv" in
  PART_MATCH lhs (terzo_library_match_conv g) tm;;

(* equality of values: literals, and the constructors of the data (and
   of the actions of linear maps, for map_is_zero) *)
let terzo_equality_theorems =
  [CONS_11; NOT_CONS_NIL; GSYM NOT_CONS_NIL; PAIR_EQ; option_INJ; option_DISTINCT;
   injectivity "char"] @
  map injectivity ["degeneracy"; "simplex"; "generator"; "combination";
                   "abelian_group"] @
  map distinctness ["simplex"; "generator"; "action"] @
  [injectivity "abstract_simplex"; injectivity "graded_generator"];;

(* the equality theorems as conversions in a net: an injectivity clause
   C a b = C a' b' <=> a = a' /\ b = b', or a distinctness clause in both
   orientations, as (C a = D b) = F *)
let terzo_equality_net =
  let clauses th = map SPEC_ALL (CONJUNCTS (SPEC_ALL th)) in
  let oriented th =
    let th = SPEC_ALL th in
    if is_neg (concl th)
    then let th' = EQF_INTRO th in
         [th'; CONV_RULE (LAND_CONV SYM_CONV) th']
    else [th] in
  let ths = flat (map oriented (flat (map clauses terzo_equality_theorems))) in
  itlist (fun th -> enter [] (lhs (concl th),REWR_CONV th)) ths empty_net;;

(* equality of two values: literals, booleans and data built from
   constructors; a conjunction of equalities is evaluated from the left,
   and stops at the first that is false *)
let rec terzo_equality_conv tm =
  let l,r = dest_eq tm in
  if aconv l r then EQT_INTRO (REFL l)
  else if is_intconst l && is_intconst r then INT_EQ_CONV tm
  else if is_numeral l && is_numeral r then NUM_EQ_CONV tm
  else if type_of l = bool_ty then
    (let th = REWRITE_CONV [] tm in
     let v = rand (concl th) in
     if v = `T` || v = `F` then th else failwith "terzo_equality_conv")
  else
    let th = tryfind (fun c -> c tm) (lookup tm terzo_equality_net) in
    let v = rand (concl th) in
    if v = `T` || v = `F` then th else TRANS th (terzo_conjunction_conv v)

and terzo_conjunction_conv tm =
  if is_conj tm then
    let a,b = dest_conj tm in
    let tha = terzo_equality_conv a in
    if rand (concl tha) = `F`
    then (LAND_CONV (K tha) THENC REWR_CONV (TAUT `F /\ t <=> F`)) tm
    else (LAND_CONV (K tha) THENC REWR_CONV (TAUT `T /\ t <=> t`) THENC
          terzo_conjunction_conv) tm
  else terzo_equality_conv tm;;

let terzo_compset =
  let cs = Compute.bool_compset () in
  Compute.add_thms
    (filter (fun th -> not (mem th [list_init_num])) terzo_definitions) cs;
  Compute.add_thms [MAP; FILTER; APPEND; REVERSE; ITLIST; LENGTH; HD; TL;
                    EX; ALL; MEM; FST; SND; LET_DEF; LET_END_DEF; ZIP;
                    MAP2] cs;
  List.iter (fun c -> Compute.add_conv c cs) terzo_arith_convs;
  Compute.add_conv (`list_init_num:num->(int->A)->A list`,2,
                    terzo_num_recursion_conv list_init_num) cs;
  Compute.add_conv (`EL:num->A list->A`,2,terzo_num_recursion_conv EL) cs;
  Compute.add_conv (`_MATCH:A->(A->B->bool)->B`,2,terzo_match_conv) cs;
  Compute.add_conv (`_FUNCTION:(A->B->bool)->A->B`,2,terzo_match_conv) cs;
  Compute.add_conv (`GABS:(A->bool)->A`,2,GEN_BETA_CONV) cs;
  Compute.add_conv (`(=):A->A->bool`,2,terzo_equality_conv) cs;
  cs;;

let terzo_eval = Compute.CBV_CONV terzo_compset;;
