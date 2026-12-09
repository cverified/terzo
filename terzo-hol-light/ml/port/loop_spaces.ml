(* ========================================================================= *)
(* The effective homology of the loop space G X of a 1-reduced space X      *)
(* (Eilenberg-Moore, through the cobar construction), as in Kenzo:           *)
(* lp-space-efhm.lisp, and the contraction of the acyclic twisted product    *)
(* X x_tau G X of ls-twisted-products.lisp                                   *)
(* (terzo-ocaml/src/loop_spaces.ml).                                         *)
(*                                                                           *)
(* With T = C X (x)_t C(G X) the twisted tensor product (acyclic) and        *)
(* Cobar = Cobar (C X), the equivalence                                      *)
(*   C(G X) <<= (Cobar (x)_t C X) (x)_t C(G X) =>> Cobar                     *)
(* is composed with the effective homology of Cobar.                         *)
(* ========================================================================= *)

needs "port/loop_groups.ml";;
needs "port/twisted_products.ml";;
needs "port/cobar.ml";;
needs "port/bicones.ml";;

(* whether two degeneracies have no index in common *)
let disjoint_indices = new_definition
  `disjoint_indices d e <=>
     match d with
       Dgop l -> match e with Dgop m -> ~(EX (\x. MEM x m) l)`;;

(* the first letter of a reduced word of dimension n popped: (0, None,
   rest) for the empty word, and otherwise (e, Some a, rest) with the
   letter a^e, e = +1 or -1, and the rest of the word as an abstract
   simplex (a letter a^k with |k| > 1 loses one factor a^(sign k)).
   Kenzo: pop-first-absm *)
let pop_first_letter = new_definition
  `pop_first_letter n l =
     match l with
       [] -> (&0,NONE,normalize_loop n [])
     | CONS (a,e) rest ->
         if e < -- &1 then
           (-- &1,SOME a,Absm (Dgop []) (Loop (CONS (a,e + &1) rest)))
         else if e > &1 then
           (&1,SOME a,Absm (Dgop []) (Loop (CONS (a,e - &1) rest)))
         else (e,SOME a,normalize_loop n rest)`;;

(* the letters of a non-degenerate simplex of G X (for a simplex that is
   not a loop, OCaml raises Invalid_argument; here the empty word) *)
let loop_letters = new_definition
  `loop_letters a =
     match a with
       Absm d s ->
         match s with
           Loop l -> l
         | _ -> []`;;

(* the loop of contraction_tilde: for i = n, ..., 0, with del the face
   d_(i+1) ... d_n y of the abstract (n+1)-simplex y of X and dgop the
   list [n; ...; i+1], the term (-1)^(i+1) (s_n ... s_(i+1) del, s_i gn)
   of degree n1 = n + 1 is added to acc when the pair has no common
   degeneracy; by recursion on i *)
let contraction_tilde_loop = tail_recursive_definition
  ["contraction_tilde_loop"]
  `?contraction_tilde_loop.
     !x n1 gn i del dgop acc.
       contraction_tilde_loop x n1 gn i del dgop acc =
         if i < &0 then acc
         else
           let a1 = degenerate (Dgop dgop) del in
           let a2 = degenerate_once i gn in
           let acc' =
             match a1 with
               Absm d1 y1 ->
                 match a2 with
                   Absm d2 y2 ->
                     if disjoint_indices d1 d2 then
                       add_combinations acc
                         (combination_of_terms n1
                            [(sign_power (i + &1),Gmsm (Crpr a1 a2))])
                     else acc in
           contraction_tilde_loop x n1 gn (i - &1)
             (abstract_face x i (i + &1) del) (APPEND dgop [i]) acc'`
  (REPEAT GEN_TAC THEN ASM_CASES_TAC `i < &0` THEN
    ASM_REWRITE_TAC[] THEN
   CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN MESON_TAC[]);;

(* h_tilde y gn of the contraction, for an abstract (n+1)-simplex y of X
   and an abstract n-simplex gn of G X: the sum over i = n, ..., 0 of
   (-1)^(i+1) (s_n ... s_(i+1) d_(i+1) ... d_n y, s_i gn), the
   degenerate pairs omitted, and 0 when y is a degeneracy of the base
   point *)
let contraction_tilde = new_definition
  `contraction_tilde x n y gn =
     match y with
       Absm d s ->
         if equal_simplex s (base_point x) /\
            degeneracy_length d = n + &1 then
           zero_combination (n + &1)
         else
           contraction_tilde_loop x (n + &1) gn n y []
             (zero_combination (n + &1))`;;

(* the contraction on the generator (xn, gn) of dimension n (Kenzo's hh),
   and h_hat on the word l of a non-degenerate n-simplex of G X; by
   recursion on the size of the word, the sum over its letters a^e of
   |e| + 1, contraction_pair calling contraction_hat on the same word.
   The two are defined together, as one function f on a sum type, with
   contraction_pair x n xn gn = f (INL (x,n,xn,gn)) and contraction_hat
   x n l = f (INR (x,n,l)), whose recursion decreases the measure 2 s + 1
   on INL (x,n,xn,gn), s the size of the word of gn, and 2 s on
   INR (x,n,l), s the size of l *)
let CONTRACTION_PAIR_HAT_EXIST =
  let tm = `?contraction_pair contraction_hat.
     (!x n xn gn.
        contraction_pair x n xn gn =
          match xn with
            Absm d s ->
              if equal_simplex s (base_point x) /\
                 degeneracy_length d = n then
                (if abstract_is_degenerate gn then
                  zero_combination (n + &1)
                 else contraction_hat x n (loop_letters gn))
              else if abstract_is_degenerate gn then
                contraction_tilde x n (degenerate_once n xn) gn
              else
                add_combinations (contraction_hat x n (loop_letters gn))
                  (contraction_tilde x n (degenerate_once n xn) gn)) /\
     (!x n l.
        contraction_hat x n l =
          let n1 = n + &1 in
          match pop_first_letter n l with
            (s,SOME y,gp) ->
              if s = &1 then
                let h_tildes =
                  subtract_combinations (contraction_tilde x n y gp)
                    (contraction_tilde x n
                       (degenerate_once n (abstract_face x n1 n1 y))
                       (Absm (Dgop []) (Loop l))) in
                if abstract_is_degenerate gp then h_tildes
                else
                  add_combinations
                    (contraction_hat x n (loop_letters gp)) h_tildes
              else if s = -- &1 then
                match gp with
                  Absm dp z ->
                    let next = abstract_face x n1 n1 y in
                    match next with
                      Absm dn w ->
                        let ht =
                          contraction_tilde x n y
                            (Absm (Dgop []) (Loop l)) in
                        if disjoint_indices dn dp then
                          subtract_combinations
                            (contraction_pair x n next gp) ht
                        else negate_combination ht
              else zero_combination n1
          | (s,NONE,gp) -> zero_combination n1)` in
  let cp,ch = match fst(strip_exists tm) with
                [cp;ch] -> cp,
                  ch | _ -> failwith "CONTRACTION_PAIR_HAT" in
  let ty = `:(simplicial_set#int#abstract_simplex#abstract_simplex) +
             (simplicial_set#int#(abstract_simplex#int)list)` in
  let f = mk_var("f",mk_fun_ty ty `:combination`) in
  let lp = list_mk_abs([`x:simplicial_set`; `n:int`;
                        `xn:abstract_simplex`; `gn:abstract_simplex`],
             mk_comb(f,mk_comb(mk_const("INL",[`:simplicial_set#int#
                 abstract_simplex#abstract_simplex`,`:A`;
               `:simplicial_set#int#(abstract_simplex#int)list`,`:B`]),
               `x:simplicial_set,n:int,xn:abstract_simplex,
                gn:abstract_simplex`)))
  and lh = list_mk_abs([`x:simplicial_set`; `n:int`;
                        `l:(abstract_simplex#int)list`],
             mk_comb(f,mk_comb(mk_const("INR",[`:simplicial_set#int#
                 abstract_simplex#abstract_simplex`,`:A`;
               `:simplicial_set#int#(abstract_simplex#int)list`,`:B`]),
               `x:simplicial_set,n:int,
                 l:(abstract_simplex#int)list`))) in
  let stm = mk_exists(f,rand(concl(TOP_DEPTH_CONV BETA_CONV
              (vsubst [lp,cp; lh,ch] (snd(strip_exists tm)))))) in
  let WSZ_MAP = prove
   (`!f l. (!ae. SND (f ae) = SND ae)
           ==> ITLIST (\(ae:abstract_simplex#int) s.
                         num_of_int (abs (SND ae)) + 1 + s)
                           (MAP f l) 0 =
               ITLIST (\(ae:abstract_simplex#int) s.
                         num_of_int (abs (SND ae)) + 1 + s) l 0`,
    GEN_TAC THEN LIST_INDUCT_TAC THEN ASM_SIMP_TAC[MAP; ITLIST]) in
  let ABSM_CASES0 = prove
   (`!a. ?d y. a = Absm (Dgop d) y`,
    MESON_TAC[cases "abstract_simplex"; cases "degeneracy"]) in
  let LOOP_LETTERS_LOOP = prove
   (`!d l. loop_letters (Absm d (Loop l)) = l`,
    REWRITE_TAC[loop_letters] THEN
      CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN
    REWRITE_TAC[]) in
  let WSZ_NORMALIZE = prove
   (`!n l. ITLIST (\(ae:abstract_simplex#int) s.
                         num_of_int (abs (SND ae)) + 1 + s)
             (loop_letters (normalize_loop n l)) 0 =
           ITLIST (\(ae:abstract_simplex#int) s.
                         num_of_int (abs (SND ae)) + 1 + s) l 0`,
    GEN_TAC THEN MATCH_MP_TAC list_INDUCT THEN CONJ_TAC THENL
     [REWRITE_TAC[normalize_loop] THEN
      CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN
      REWRITE_TAC[LOOP_LETTERS_LOOP; MAP; ITLIST];
      ALL_TAC] THEN
    REWRITE_TAC[FORALL_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC [`a:abstract_simplex`; `e:int`;
                         `t:(abstract_simplex#int)list`] THEN
    DISCH_THEN(K ALL_TAC) THEN
    X_CHOOSE_THEN `d0:int list` (X_CHOOSE_THEN `y0:simplex` SUBST1_TAC)
      (SPEC `a:abstract_simplex` ABSM_CASES0) THEN
    REWRITE_TAC[normalize_loop] THEN
    CONV_TAC(ONCE_DEPTH_CONV MATCH_CONV) THEN
    CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
      REWRITE_TAC[LOOP_LETTERS_LOOP] THEN
    MATCH_MP_TAC WSZ_MAP THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC [`b:abstract_simplex`; `f:int`] THEN
    X_CHOOSE_THEN `d:int list` (X_CHOOSE_THEN `z:simplex` SUBST1_TAC)
      (SPEC `b:abstract_simplex` ABSM_CASES0) THEN
    CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN
    REWRITE_TAC[injectivity "abstract_simplex";
      injectivity "degeneracy"] THEN
    CONV_TAC(TOP_DEPTH_CONV UNWIND_CONV) THEN
    REWRITE_TAC[EXISTS_UNIQUE_REFL; SELECT_REFL]) in
  let WSZ_POP = prove
   (`!n l s y gp.
       pop_first_letter n l = (s,SOME y,gp)
       ==> ITLIST (\(ae:abstract_simplex#int) s.
                     num_of_int (abs (SND ae)) + 1 + s)
             (loop_letters gp) 0 <
           ITLIST (\(ae:abstract_simplex#int) s.
                     num_of_int (abs (SND ae)) + 1 + s) l 0`,
    GEN_TAC THEN MATCH_MP_TAC list_INDUCT THEN CONJ_TAC THENL
     [REWRITE_TAC[pop_first_letter] THEN
      CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN
      REWRITE_TAC[PAIR_EQ; option_DISTINCT];
      ALL_TAC] THEN
    REWRITE_TAC[FORALL_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC [`a:abstract_simplex`; `e:int`;
                         `t:(abstract_simplex#int)list`] THEN
    DISCH_THEN(K ALL_TAC) THEN
    REWRITE_TAC[pop_first_letter] THEN
    CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN
    REPEAT GEN_TAC THEN REPEAT COND_CASES_TAC THEN
    REWRITE_TAC[PAIR_EQ; option_INJ] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
    REWRITE_TAC[LOOP_LETTERS_LOOP; WSZ_NORMALIZE; ITLIST] THEN
    REWRITE_TAC[LT_ADD_RCANCEL; ARITH_RULE `a + 1 + s < b + 1 + s
      <=> a < b`;
                ARITH_RULE `s < a + 1 + s`] THEN
    MATCH_MP_TAC NUM_OF_INT_LT THEN ASM_ARITH_TAC) in
  (* the recursion by WF_REC on the measure of the termination: the
     body hbody of f, by cases on the sum, agrees for f and g that
     agree below the argument (prove_general_recursive_function_exists
     took 25 s for this) *)
  let w = `\l. ITLIST (\(ae:abstract_simplex#int) s.
                         num_of_int (abs (SND ae)) + 1 + s) l 0` in
  let ww l = rhs(concl(BETA_CONV(mk_comb(w,l)))) in
  let lty = `:simplicial_set#int#abstract_simplex#abstract_simplex`
  and rty = `:simplicial_set#int#(abstract_simplex#int)list` in
  let a = mk_var("a",lty) and b = mk_var("b",rty) in
  let r1,r2 = match conjuncts(snd(dest_exists stm)) with
                [c1;c2] -> rhs(snd(strip_forall c1)),
                           rhs(snd(strip_forall c2))
              | _ -> failwith "CONTRACTION_PAIR_HAT_EXIST" in
  let fa = mk_comb(`FST:simplicial_set#int#abstract_simplex#
                     abstract_simplex->simplicial_set`,a) in
  let r1' = vsubst [fa,`x:simplicial_set`;
                    `FST(SND(a:simplicial_set#int#abstract_simplex#
                       abstract_simplex))`,`n:int`;
                    `FST(SND(SND(a:simplicial_set#int#abstract_simplex#
                       abstract_simplex)))`,`xn:abstract_simplex`;
                    `SND(SND(SND(a:simplicial_set#int#abstract_simplex#
                       abstract_simplex)))`,`gn:abstract_simplex`] r1
  and r2' = vsubst [`FST(b:simplicial_set#int#(abstract_simplex#int)
                      list)`,`x:simplicial_set`;
                    `FST(SND(b:simplicial_set#int#(abstract_simplex#int)
                      list))`,`n:int`;
                    `SND(SND(b:simplicial_set#int#(abstract_simplex#int)
                      list))`,`l:(abstract_simplex#int)list`] r2 in
  let u = mk_var("u",ty) in
  let hbody = list_mk_abs([f;u],
    mk_comb(mk_comb(mk_comb(`\(p:A->combination) (q:B->combination)
               (z:A+B). match z with INL (a:A) -> p a | INR
                 (b:B) -> q b`
      |> inst [lty,`:A`; rty,`:B`], mk_abs(a,r1')), mk_abs(b,
        r2')),u)) in
  let meas = mk_abs(u, mk_comb(mk_comb(mk_comb(
      inst [lty,`:A`; rty,`:B`]
        `\(p:A->num) (q:B->num) (z:A+B).
           match z with INL (a:A) -> p a | INR (b:B) -> q b`,
      mk_abs(a, mk_binop `(+):num->num->num` (mk_binop
        `( * ):num->num->num`
        `2` (ww `loop_letters (SND(SND(SND(a:simplicial_set#int#
                 abstract_simplex#abstract_simplex))))`)) `1`)),
      mk_abs(b, mk_binop `( * ):num->num->num` `2`
        (ww `SND(SND(b:simplicial_set#int#(abstract_simplex#int)
               list))`))),u)) in
  let SUM_MATCH = prove
   (`(!p q (x:A). (match INL x with INL (a:A) -> p a | INR (b:B) -> q b)
                  = (p x:C)) /\
     (!p q (y:B). (match INR y with INL (a:A) -> p a | INR (b:B) -> q b)
                  = (q y:C))`,
    REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
    CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN REFL_TAC) in
  let red = CONV_TAC(TOP_DEPTH_CONV BETA_CONV) THEN
            REWRITE_TAC[SUM_MATCH; FST; SND] THEN
            CONV_TAC(TOP_DEPTH_CONV BETA_CONV) in
  let wfrec = MATCH_MP WF_REC (ISPEC meas WF_MEASURE) in
  let CONG = prove(lhand(concl(ISPEC hbody wfrec)),
    GEN_TAC THEN GEN_TAC THEN
    REWRITE_TAC[FORALL_SUM_THM; FORALL_PAIR_THM; MEASURE] THEN
    CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`x:simplicial_set`; `n:int`;
        `xn:abstract_simplex`; `gn:abstract_simplex`] THEN
      red THEN DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`x:simplicial_set`; `n:int`;
        `loop_letters gn`]) THEN
      REWRITE_TAC[ARITH_RULE `2 * a < 2 * a + 1`] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]);
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`x:simplicial_set`; `n:int`;
      `l:(abstract_simplex#int)list`] THEN
    red THEN DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN
    MP_TAC(ISPECL [`n:int`; `l:(abstract_simplex#int)list`]
      WSZ_POP) THEN
    SUBGOAL_THEN `(?s gp. pop_first_letter n l = (s,NONE,gp)) \/
                  (?s y gp. pop_first_letter n l = (s,SOME y,gp))`
      (REPEAT_TCL DISJ_CASES_THEN (REPEAT_TCL CHOOSE_THEN SUBST1_TAC))
    THENL
     [SPEC_TAC(`pop_first_letter n l`,
        `t:int#(abstract_simplex)option#abstract_simplex`) THEN
      REWRITE_TAC[FORALL_PAIR_THM; PAIR_EQ] THEN
      MAP_EVERY X_GEN_TAC [`s:int`; `yo:(abstract_simplex)option`;
        `gp:abstract_simplex`] THEN
      STRUCT_CASES_TAC(ISPEC `yo:(abstract_simplex)option`
        (cases "option")) THEN
      MESON_TAC[option_DISTINCT];
      CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
      CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPECL [`s:int`; `y:abstract_simplex`;
      `gp:abstract_simplex`]) THEN
    REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN (subst [`f:(simplicial_set#int#abstract_simplex#
        abstract_simplex)+(simplicial_set#int#(abstract_simplex#int)
        list)->combination`,f] `(f:(simplicial_set#int#abstract_simplex#
        abstract_simplex)+(simplicial_set#int#(abstract_simplex#int)
        list)->combination) (INR (x,n,loop_letters gp)) =
        g (INR (x,n,loop_letters gp)) /\
        !w. f (INL (x,n,w,gp)) = g (INL (x,n,w,gp))`)
      STRIP_ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      POP_ASSUM MP_TAC THEN ARITH_TAC;
      ALL_TAC] THEN
    CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
    CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN
    ASM_REWRITE_TAC[]) in
  let th = MP (ISPEC hbody wfrec) CONG in
  let th = prove(stm,
    X_CHOOSE_TAC f th THEN EXISTS_TAC f THEN CONJ_TAC THEN
    REPEAT GEN_TAC THEN
      FIRST_ASSUM(fun th' -> GEN_REWRITE_TAC LAND_CONV [th']) THEN
      red THEN REFL_TAC) in
  prove(tm,
    X_CHOOSE_TAC f th THEN MAP_EVERY EXISTS_TAC [lp; lh] THEN
    CONV_TAC(TOP_DEPTH_CONV BETA_CONV) THEN FIRST_ASSUM ACCEPT_TAC);;

(* the contraction on the generator (xn, gn) of dimension n (Kenzo's hh),
   and h_hat on the word l of a non-degenerate n-simplex of G X: the
   equations of CONTRACTION_PAIR_HAT_EXIST above *)
let contraction_pair,contraction_hat =
  let th = new_specification ["contraction_pair"; "contraction_hat"]
             CONTRACTION_PAIR_HAT_EXIST in
  CONJUNCT1 th,CONJUNCT2 th;;
(* the contraction of the chains of the acyclic twisted product
   X x_tau G X (a homotopy of degree 1 between the identity and the
   projection on the base point in degree 0), on the given complex of
   chains of the twisted product (on a generator that is not a product
   simplex, OCaml raises Invalid_argument; here the zero combination).
   Kenzo: crts-contraction *)
let twisted_product_contraction = new_definition
  `twisted_product_contraction x ctotal =
     map_on_generators ctotal ctotal (&1) (\n g.
       match g with
         Gmsm (Crpr xn gn) -> contraction_pair x n xn gn
       | _ -> zero_combination (n + &1))`;;

(* the twisting perturbation of Cobar (x) (C X (x) M), for any complex M
   of the given complex c of such tensors: [w] (x) (x (x) m) goes to the
   sum of [w | x'] (x) (x'' (x) m) over the terms x' (x) x'' of the
   coproduct of x with x' of positive degree (a term of the coproduct
   that is not a tensor, where OCaml raises Invalid_argument, is
   omitted; on a generator of another form, the zero combination).
   Kenzo: ls-hat-left-perturbation *)
let cobar_twisting_perturbation = new_definition
  `cobar_twisting_perturbation clgb c =
     let dl = coproduct clgb in
     map_on_generators c c (-- &1) (\n g.
       match g with
         Tnpr (Deg d1 (Allp l)) (Deg d2 (Tnpr (Deg d21 x) (Deg
           d22 m))) ->
           (match apply_map_generator dl d21 x with
              Cmbn e terms ->
                combination_of_terms (n - &1)
                  (list_filter_map (\(a,t).
                       match t with
                         Tnpr (Deg p x1) (Deg q x2) ->
                           if p >= &1 then
                             SOME (a,
                                   Tnpr (Deg (d1 + p - &1)
                                           (Allp (APPEND l [Deg p x1])))
                                     (Deg (q + d22)
                                        (Tnpr (Deg q x2) (Deg d22 m))))
                           else NONE
                       | _ -> NONE)
                     terms))
       | _ -> zero_combination (n - &1))`;;

(* the bound for a perturbation that only acts when it shortens the cobar
   word on the left (see loop_space): the length of the word plus one
   (for a generator of another form, OCaml raises Invalid_argument; here
   0) *)
let cobar_length_bound = new_definition
  `cobar_length_bound (n:int) g =
     match g with
       Tnpr (Deg d (Allp l)) y -> list_length l + &1
     | _ -> &0`;;

(* the bound for a perturbation that lowers the degree of the right
   factor by at least two while the homotopy raises it by one: that
   degree plus one (for a generator that is not a tensor, OCaml raises
   Invalid_argument; here 0) *)
let right_degree_bound = new_definition
  `right_degree_bound (n:int) g =
     match g with
       Tnpr y (Deg q z) -> q + &1
     | _ -> &0`;;

(* the loop space G X of a 1-reduced space X with its effective
   homology.  Preconditions: X has one vertex and no non-degenerate
   1-simplex; the effective complex E of X has E_1 = 0; and the
   differential of the top complex of the equivalence of X vanishes in
   degree 1 (the vertical cobar complex of that top needs it).  OCaml
   checks that E_0 has one generator and E_1 = 0, and raises
   Invalid_argument otherwise (here the space is the same expression;
   effective_vertical_cobar, which OCaml also lets check E_1 = 0, gives
   the empty basis there).  The result satisfies them again when X has no
   non-degenerate 2-simplex either, E_2 = 0, and the differential of
   that top complex vanishes in degree 2 too: so G can be applied m
   times to a space that has all this in the degrees 1 to m, such as
   the sphere S^(m+1).  The left reduction:
   (Cobar (x)_t C X) (x) C(G X) => C(G X), perturbed by the twisting of
   C X (x)_t C(G X), which only matters where the homotopy shortens the
   cobar word (Kenzo: ls-left-hmeq-left-reduction); the right reduction:
   Cobar (x) (C X (x)_t C(G X)) => Cobar, by the contraction of the
   twisted tensor product, perturbed by the twisting of Cobar (x)_t C X
   (Kenzo: ls-left-hmeq-right-reduction).  Kenzo: loop-space,
   loop-space-efhm *)
let loop_space = new_definition
  `loop_space sx =
     match sx with
       Space x ex ->
         let cx = efhm_complex ex in
         let g = loop_group x in
         let gx = group_simplicial_set g in
         let cg = chains gx in
         let tau = canonical_twisting x g in
         let cxg = tensor_product cx cg in
         match twisted_eilenberg_zilber tau cxg with
           (ez,Pert ez_delta bz) ->
             let cxtg = reduction_bottom ez in
             let clgb = simplicial_coalgebra x cx in
             let cob = cobar clgb in
             let uu = tensor_product cob cxg in
             let ut = tensor_product cob cxtg in
             let tu = perturbed_complex uu
                        (cobar_twisting_perturbation clgb uu) in
             let hat = perturbed_complex ut
                         (cobar_twisting_perturbation clgb ut) in
             let bp = Gmsm (base_point x) in
             let empty_word = Allp [] in
             let f_a =
               map_on_generators tu cg (&0) (\n t.
                 match t with
                   Tnpr (Deg d1 (Allp [])) (Deg d2 (Tnpr (Deg p y)
                     (Deg q l)))
                   -> if d1 = &0
                     /\ p = &0 then generator_combination n l
                      else zero_combination n
                 | _ -> zero_combination n) in
             let g_a =
               map_on_generators cg tu (&0) (\n l.
                 generator_combination n
                   (Tnpr (Deg (&0) empty_word)
                      (Deg n (Tnpr (Deg (&0) bp) (Deg n l))))) in
             let h_a =
               map_on_generators tu tu (&1) (\n t.
                 match t with
                   Tnpr (Deg d1 (Allp (CONS a w0)))
                        (Deg d2 (Tnpr (Deg p y) (Deg d22 l))) ->
                     if p = &0 then
                       let rw = REVERSE (CONS a w0) in
                       match HD rw with
                         Deg e c ->
                           generator_combination (n + &1)
                             (Tnpr (Deg (d1 - e + &1)
                                      (Allp (REVERSE (TL rw))))
                                (Deg (d2 + e)
                                   (Tnpr (Deg e c) (Deg d22 l))))
                     else zero_combination (n + &1)
                 | _ -> zero_combination (n + &1)) in
             let red_a =
               special_perturbation_lemma (Rdct tu cg f_a g_a h_a)
                 (Pert (tensor_maps tu tu (identity_map cob) ez_delta)
                    cobar_length_bound)
                 hat in
             let contraction =
               twisted_product_contraction x (reduction_top ez) in
             let tensor_contraction =
               compose_maps_memoized (reduction_f ez)
                 (compose_maps contraction (reduction_g ez)) in
             let unit = Tnpr (Deg (&0) bp) (Deg (&0) (Gmsm
               (Loop []))) in
             let f_b =
               map_on_generators ut cob (&0) (\n t.
                 match t with
                   Tnpr (Deg p w) (Deg q z) ->
                     if q = &0 then generator_combination n w
                     else zero_combination n
                 | _ -> zero_combination n) in
             let g_b =
               map_on_generators cob ut (&0) (\n w.
                 generator_combination n (Tnpr (Deg n w) (Deg
                   (&0) unit))) in
             let h_b =
               tensor_maps ut ut (identity_map cob)
                 tensor_contraction in
             let red_b =
               special_perturbation_lemma (Rdct ut cob f_b g_b h_b)
                 (Pert (cobar_twisting_perturbation clgb ut)
                    right_degree_bound)
                 hat in
             match cobar_efhm clgb cob ex with
               Efhm ce cb ->
                 Space gx (Efhm (compose_equivalences (Hmeq
                   red_a red_b) ce)
                            cb)`;;
