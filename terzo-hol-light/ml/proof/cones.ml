(* ========================================================================= *)
(* Cones (blueprint, section "Reductions, equivalences and the perturbation  *)
(* lemmas", subsection "Cones").                                             *)
(* ========================================================================= *)

needs "proof/reductions.ml";;
needs "port/cones.ml";;

(* ------------------------------------------------------------------------- *)
(* Lemma "Cone combinations".                                                *)
(* ------------------------------------------------------------------------- *)

(* the membership of the generators of the cone of a map from m1 to m0 *)
let cone_member = new_definition
  `cone_member m0 m1 n g =
     match g with
       Con0 x -> m0 n x
     | Con1 x -> m1 (n - &1) x
     | _ -> F`;;

(* the membership of the cone of phi *)
let CONE_MEMBER = prove
 (`!phi. complex_member (cone phi) =
         cone_member (complex_member (map_target phi))
           (complex_member (map_source phi))`,
  REWRITE_TAC[FUN_EQ_THM; cone; LET_DEF; LET_END_DEF; chain_complex;
    complex_member; cone_member]);;

(* the generators of the terms with a constructor applied to their
   generators *)
let MAP_SND_MAP_CONSTRUCTOR = prove
 (`!(C:generator->generator) l.
     MAP SND (MAP (\(c:int,g). (c,C g)) l) = MAP C (MAP SND l)`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[MAP] THEN
  STRUCT_CASES_TAC(ISPEC `h:int#generator` PAIR_SURJECTIVE) THEN
  REWRITE_TAC[]);;

(* the terms with a constructor applied to their generators *)
let MEM_TERMS_MAP_CONSTRUCTOR = prove
 (`!(C:generator->generator) l a g.
     MEM (a,g) (MAP (\(c:int,g). (c,C g)) l) <=>
     ?x. g = C x /\ MEM (a,x) l`,
  REWRITE_TAC[MEM_MAP; EXISTS_PAIR_THM; PAIR_EQ] THEN MESON_TAC[]);;

(* a constructor that keeps the order keeps term lists valid *)
let VALID_TERMS_MAP_CONSTRUCTOR = prove
 (`!C:generator->generator.
     (!a b. compare_generator (C a) (C b) = compare_generator a b)
     ==> !l. valid_terms (MAP (\(c:int,g). (c,C g)) l)
       <=> valid_terms l`,
  GEN_TAC THEN DISCH_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[MAP; VALID_TERMS_CLAUSES] THEN
  STRUCT_CASES_TAC(ISPEC `h:int#generator` PAIR_SURJECTIVE) THEN
  ASM_REWRITE_TAC[VALID_TERMS_CLAUSES; MAP_SND_MAP_CONSTRUCTOR] THEN
  REWRITE_TAC[MEM_MAP] THEN ASM_MESON_TAC[]);;

(* the chain of the terms with a constructor C applied to their
   generators: the linear extension of C on the chain *)
let TERMS_CHAIN_MAP_CONSTRUCTOR = prove
 (`!(C:generator->generator) l.
     terms_chain (MAP (\(c:int,g). (c,C g)) l) =
     frag_extend (\x. frag_of (C x)) (terms_chain l)`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[MAP; terms_chain; FRAG_EXTEND_0] THEN
  STRUCT_CASES_TAC(ISPEC `h:int#generator` PAIR_SURJECTIVE) THEN
  REWRITE_TAC[terms_chain; FRAG_EXTEND_ADD; FRAG_EXTEND_CMUL;
    FRAG_EXTEND_OF]);;

(* the Con0 generators come before the Con1 generators *)
let COMPARE_CON0_CON1 = prove
 (`!a b. compare_generator (Con0 a) (Con1 b) < &0`,
  REPEAT GEN_TAC THEN
  W(fun (_,w) -> MP_TAC(PART_MATCH (lhand o rand)
     (last (CONJUNCTS COMPARE_GENERATOR)) (lhand w))) THEN
  REWRITE_TAC[generator_constructor_index; compare_int;
    int_compare] THEN
  CONV_TAC INT_REDUCE_CONV THEN SIMP_TAC[] THEN
    CONV_TAC INT_REDUCE_CONV);;

(* cone_combination of valid combinations is valid, with chain
   iota_0 (chain_of b) + iota_1 (chain_of a) *)
let CONE_COMBINATION = prove
 (`!m0 m1 n b a.
     combination_in m0 n b /\ combination_in m1 (n - &1) a
     ==> combination_in (cone_member m0 m1) n (cone_combination b a) /\
         chain_of (cone_combination b a) =
         frag_add (frag_extend (\x. frag_of (Con0 x)) (chain_of b))
                  (frag_extend (\x. frag_of (Con1 x)) (chain_of a))`,
  REPEAT GEN_TAC THEN
  COMBINATION_CASES_TAC `b:combination` `p:int`
    `l:(int#generator)list` THEN
  COMBINATION_CASES_TAC `a:combination` `q:int`
    `k:(int#generator)list` THEN
  REWRITE_TAC[cone_combination] THEN
  CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN
  REWRITE_TAC[combination_in; chain_of; TERMS_CHAIN_APPEND;
    TERMS_CHAIN_MAP_CONSTRUCTOR] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[VALID_TERMS_APPEND] THEN
  ASM_SIMP_TAC[VALID_TERMS_MAP_CONSTRUCTOR; COMPARE_GENERATOR;
    MAP_SND_MAP_CONSTRUCTOR; MEM_APPEND; MEM_TERMS_MAP_CONSTRUCTOR] THEN
  REWRITE_TAC[MEM_MAP] THEN
  CONJ_TAC THENL [MESON_TAC[COMPARE_CON0_CON1]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[cone_member] THEN
  CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN ASM_MESON_TAC[]);;

(* list_filter_map of a concatenation *)
let LIST_FILTER_MAP_APPEND = prove
 (`!(f:A->B option) l m.
     list_filter_map f (APPEND l m) =
     APPEND (list_filter_map f l) (list_filter_map f m)`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
    ASM_REWRITE_TAC[APPEND; list_filter_map] THEN
  GEN_TAC THEN
  MP_TAC(ISPEC `(f:A->B option) h` (cases "option")) THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN
  REWRITE_TAC[APPEND]);;

(* list_filter_map undoes a constructor that it inverts, and removes
   the terms of a constructor that it drops *)
let LIST_FILTER_MAP_TERMS_CONSTRUCTOR = prove
 (`!(C:generator->generator) f l.
     ((!c x. f (c,C x) = SOME (c,x))
      ==> list_filter_map f (MAP (\(c:int,g). (c,C g)) l) = l) /\
     ((!c x. f (c,C x) = NONE)
      ==> list_filter_map f (MAP (\(c:int,g). (c,C g)) l) = [])`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[MAP; list_filter_map] THEN
  STRUCT_CASES_TAC(ISPEC `h:int#generator` PAIR_SURJECTIVE) THEN
  REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
  CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN ASM_SIMP_TAC[]);;

(* keeping the terms of one order-preserving constructor, without the
   constructor, keeps a term list valid *)
let VALID_TERMS_FILTER_CONSTRUCTOR = prove
 (`!(C:generator->generator) f.
     (!a b. compare_generator (C a) (C b) = compare_generator a b) /\
     (!c g y. f (c,g) = SOME y <=> ?x. g = C x /\ y = (c:int,x))
     ==> !l. valid_terms l ==> valid_terms (list_filter_map f l)`,
  GEN_TAC THEN GEN_TAC THEN STRIP_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[list_filter_map; VALID_TERMS_CLAUSES] THEN
  STRUCT_CASES_TAC(ISPEC `h:int#generator` PAIR_SURJECTIVE) THEN
  REWRITE_TAC[VALID_TERMS_CLAUSES] THEN STRIP_TAC THEN
  MP_TAC(ISPEC `(f:int#generator->(int#generator)option) (x,y)`
    (cases "option")) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN ASM_SIMP_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
  ASM_SIMP_TAC[VALID_TERMS_CLAUSES] THEN
  REWRITE_TAC[MEM_MAP; MEM_LIST_FILTER_MAP; EXISTS_PAIR_THM] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `p2' = (C:generator->generator) p2` SUBST_ALL_TAC THENL
   [ASM_MESON_TAC[PAIR_EQ]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `(C:generator->generator) p2`) THEN
  ASM_REWRITE_TAC[MEM_MAP; EXISTS_PAIR_THM] THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_MESON_TAC[]);;

(* the two functions of split_cone_combination keep exactly the Con0
   and the Con1 terms *)
let CONE_PARTS_SOME = prove
 (`(!c g y.
      (\(a:int,g). match g with Con0 b -> SOME (a,
        b) | _ -> NONE) (c,g) =
      SOME y <=> ?x. g = Con0 x /\ y = (c,x)) /\
   (!c g y.
      (\(a:int,g). match g with Con1 b -> SOME (a,
        b) | _ -> NONE) (c,g) =
      SOME y <=> ?x. g = Con1 x /\ y = (c,x))`,
  REWRITE_TAC[] THEN CONJ_TAC THEN REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC(SPEC `g:generator` (CONJUNCT1 generator_CASES)) THEN
  CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN
  REWRITE_TAC[option_DISTINCT; option_INJ; distinctness "generator";
    injectivity "generator"] THEN MESON_TAC[]);;

(* the two functions of split_cone_combination on Con0 and Con1
   terms *)
let CONE_PARTS_VALUES = prove
 (`(!c x. (\(a:int,g). match g with Con0 b -> SOME (a,b) | _ -> NONE)
            (c,Con0 x) = SOME (c,x)) /\
   (!c x. (\(a:int,g). match g with Con0 b -> SOME (a,b) | _ -> NONE)
            (c,Con1 x) = NONE) /\
   (!c x. (\(a:int,g). match g with Con1 b -> SOME (a,b) | _ -> NONE)
            (c,Con0 x) = NONE) /\
   (!c x. (\(a:int,g). match g with Con1 b -> SOME (a,b) | _ -> NONE)
            (c,Con1 x) = SOME (c,x))`,
  REWRITE_TAC[] THEN CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN
  REWRITE_TAC[]);;

(* the chain of a term list of cone generators is the sum of the Con0
   part and the Con1 part *)
let CONE_TERMS_CHAIN_SPLIT = prove
 (`!l. (!a g. MEM (a,g) l ==> (?x. g = Con0 x) \/ (?x. g = Con1 x))
       ==> terms_chain l =
           frag_add
             (frag_extend (\x. frag_of (Con0 x))
               (terms_chain (list_filter_map
                 (\(a:int,g). match g with Con0 b -> SOME (a,b)
                                         | _ -> NONE) l)))
             (frag_extend (\x. frag_of (Con1 x))
               (terms_chain (list_filter_map
                 (\(a:int,g). match g with Con1 b -> SOME (a,b)
                                         | _ -> NONE) l)))`,
  LIST_INDUCT_TAC THEN
  REWRITE_TAC[list_filter_map; terms_chain; FRAG_EXTEND_0; MEM] THEN
  REWRITE_TAC[FRAG_MODULE `frag_add frag_0 frag_0:generator
    frag = frag_0`] THEN
  STRUCT_CASES_TAC(ISPEC `h:int#generator` PAIR_SURJECTIVE) THEN
  REWRITE_TAC[PAIR_EQ] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`x:int`; `y:generator`]) THEN
  REWRITE_TAC[] THEN STRIP_TAC THEN FIRST_X_ASSUM SUBST1_TAC THEN
  SIMP_TAC[LIST_FILTER_MAP_SOME; LIST_FILTER_MAP_NONE;
    CONE_PARTS_VALUES] THEN
  REWRITE_TAC[terms_chain; FRAG_EXTEND_ADD; FRAG_EXTEND_CMUL;
    FRAG_EXTEND_OF] THEN CONV_TAC FRAG_MODULE);;

(* split_cone_combination is the inverse of cone_combination on
   combinations of cone generators *)
let SPLIT_CONE_COMBINATION = prove
 (`(!m0 m1 n x.
      combination_in (cone_member m0 m1) n x
      ==> combination_in m0 n (FST (split_cone_combination x)) /\
          combination_in m1 (n - &1) (SND (split_cone_combination x)) /\
          cone_combination (FST (split_cone_combination x))
            (SND (split_cone_combination x)) = x) /\
   (!m0 m1 n b a.
      combination_in m0 n b /\ combination_in m1 (n - &1) a
      ==> split_cone_combination (cone_combination b a) = (b,a))`,
  CONJ_TAC THENL
   [REPEAT GEN_TAC THEN
    COMBINATION_CASES_TAC `x:combination` `p:int`
      `l:(int#generator)list` THEN
    REWRITE_TAC[split_cone_combination] THEN
    DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE[combination_in]) THEN
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    SUBGOAL_THEN `!a g. MEM (a:int,g) l ==>
      (?x. g = Con0 x) \/ (?x. g = Con1 x)`
    ASSUME_TAC THENL
     [REPEAT GEN_TAC THEN DISCH_THEN(fun th -> FIRST_X_ASSUM(MP_TAC o
        C MATCH_MP th)) THEN
      STRUCT_CASES_TAC(SPEC `g:generator` (CONJUNCT1
        generator_CASES)) THEN
      REWRITE_TAC[cone_member] THEN
        CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN
      REWRITE_TAC[distinctness "generator";
        injectivity "generator"] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC(TAUT `a /\ b /\ (a /\ b ==> c) ==> a /\ b /\ c`) THEN
    CONJ_TAC THENL [ALL_TAC; CONJ_TAC] THENL
     [REWRITE_TAC[combination_in] THEN
      MP_TAC(ISPECL [`Con0`; `(\(a:int,
        g). match g with Con0 b -> SOME (a,b)
                                               | _ -> NONE)`]
        VALID_TERMS_FILTER_CONSTRUCTOR) THEN
      REWRITE_TAC[CONE_PARTS_SOME; COMPARE_GENERATOR] THEN
      DISCH_THEN(MP_TAC o SPEC `l:(int#generator)list`) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      REWRITE_TAC[MEM_LIST_FILTER_MAP; EXISTS_PAIR_THM;
        CONE_PARTS_SOME] THEN
      REPEAT STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`p1:int`; `p2:generator`] o
        check (fun th -> can (find_term (fun t -> is_const t &&
          fst(dest_const t) = "cone_member")) (concl th))) THEN
            ASM_REWRITE_TAC[] THEN
      ASM_REWRITE_TAC[cone_member] THEN
      CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN
      RULE_ASSUM_TAC(REWRITE_RULE[PAIR_EQ]) THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[combination_in] THEN
      MP_TAC(ISPECL [`Con1`; `(\(a:int,
        g). match g with Con1 b -> SOME (a,b)
                                               | _ -> NONE)`]
        VALID_TERMS_FILTER_CONSTRUCTOR) THEN
      REWRITE_TAC[CONE_PARTS_SOME; COMPARE_GENERATOR] THEN
      DISCH_THEN(MP_TAC o SPEC `l:(int#generator)list`) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      REWRITE_TAC[MEM_LIST_FILTER_MAP; EXISTS_PAIR_THM;
        CONE_PARTS_SOME] THEN
      REPEAT STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`p1:int`; `p2:generator`] o
        check (fun th -> can (find_term (fun t -> is_const t &&
          fst(dest_const t) = "cone_member")) (concl th))) THEN
            ASM_REWRITE_TAC[] THEN
      ASM_REWRITE_TAC[cone_member] THEN
      CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN
      RULE_ASSUM_TAC(REWRITE_RULE[PAIR_EQ]) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o MATCH_MP CONE_COMBINATION) THEN
    REWRITE_TAC[chain_of] THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[GSYM(MATCH_MP
      CONE_TERMS_CHAIN_SPLIT th)])
    THEN REWRITE_TAC[cone_combination] THEN
    CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN
    REWRITE_TAC[combination_in; chain_of;
      injectivity "combination"] THEN
    STRIP_TAC THEN MATCH_MP_TAC VALID_TERMS_CHAIN_INJECTIVE THEN
    ASM_REWRITE_TAC[];
    REPEAT GEN_TAC THEN
    COMBINATION_CASES_TAC `b:combination` `p:int`
      `l:(int#generator)list` THEN
    COMBINATION_CASES_TAC `a:combination` `q:int`
      `k:(int#generator)list` THEN
    REWRITE_TAC[combination_in] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[cone_combination] THEN
    CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN
    REWRITE_TAC[split_cone_combination; LIST_FILTER_MAP_APPEND] THEN
    SIMP_TAC[LIST_FILTER_MAP_TERMS_CONSTRUCTOR; CONE_PARTS_VALUES] THEN
    REWRITE_TAC[APPEND; APPEND_NIL]]);;

(* ------------------------------------------------------------------------- *)
(* Theorem "Cones".                                                          *)
(* ------------------------------------------------------------------------- *)

(* the membership and the differential of a cone on its generators *)
let CONE_CLAUSES = prove
 (`(!phi n x. complex_member (cone phi) n (Con0 x) <=>
              complex_member (map_target phi) n x) /\
   (!phi n x. complex_member (cone phi) n (Con1 x) <=>
              complex_member (map_source phi) (n - &1) x) /\
   (!phi n g. complex_member (cone phi) n g
              ==> (?x. g = Con0 x) \/ (?x. g = Con1 x)) /\
   (!phi n x. differential (cone phi) n (Con0 x) =
              cone_combination (differential (map_target phi) n x)
                (zero_combination (n - &2))) /\
   (!phi n x. differential (cone phi) n (Con1 x) =
              cone_combination (apply_map_generator phi (n - &1) x)
                (negate_combination
                   (differential (map_source phi) (n - &1) x)))`,
  REWRITE_TAC[cone; LET_DEF; LET_END_DEF; chain_complex;
    complex_member; differential] THEN
  CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN REWRITE_TAC[] THEN
  REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC(SPEC `g:generator` (CONJUNCT1 generator_CASES)) THEN
  CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN
  REWRITE_TAC[distinctness "generator"; injectivity "generator"] THEN
  MESON_TAC[]);;

(* the chain of cone_combination b a, for any combinations *)
let CHAIN_OF_CONE_COMBINATION = prove
 (`!b a. chain_of (cone_combination b a) =
         frag_add (frag_extend (\x. frag_of (Con0 x)) (chain_of b))
                  (frag_extend (\x. frag_of (Con1 x)) (chain_of a))`,
  REPEAT GEN_TAC THEN
  COMBINATION_CASES_TAC `b:combination` `p:int`
    `l:(int#generator)list` THEN
  COMBINATION_CASES_TAC `a:combination` `q:int`
    `k:(int#generator)list` THEN
  REWRITE_TAC[cone_combination] THEN
  CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN
  REWRITE_TAC[chain_of; TERMS_CHAIN_APPEND;
    TERMS_CHAIN_MAP_CONSTRUCTOR]);;

(* a linear extension after the linear extension of a constructor *)
let FRAG_EXTEND_CONSTRUCTOR = prove
 (`!(f:generator->generator frag) (C:A->generator) u.
     frag_extend f (frag_extend (\x. frag_of (C x)) u) =
     frag_extend (\x. f (C x)) u`,
  REWRITE_TAC[FRAG_EXTEND_FRAG_EXTEND; FRAG_EXTEND_OF]);;

(* the chains of scale_combination and negate_combination, for any
   combination *)
let CHAIN_OF_SCALE_COMBINATION = prove
 (`!c x. chain_of (scale_combination c x) = frag_cmul c (chain_of x) /\
         chain_of (negate_combination x) = frag_neg (chain_of x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[negate_combination] THEN
  COMBINATION_CASES_TAC `x:combination` `p:int`
    `l:(int#generator)list` THEN
  REWRITE_TAC[scale_combination; chain_of; SCALE_TERMS_CHAIN] THEN
  CONV_TAC FRAG_MODULE);;

(* the linear extension of a pointwise sum, difference, opposite or
   multiple of functions *)
let FRAG_EXTEND_POINTWISE = prove
 (`(!(f:A->B frag) g c.
      frag_extend (\x. frag_add (f x) (g x)) c =
      frag_add (frag_extend f c) (frag_extend g c)) /\
   (!(f:A->B frag) g c.
      frag_extend (\x. frag_sub (f x) (g x)) c =
      frag_sub (frag_extend f c) (frag_extend g c)) /\
   (!(f:A->B frag) c.
      frag_extend (\x. frag_neg (f x)) c = frag_neg (frag_extend f c))
        /\
   (!(f:A->B frag) k c.
      frag_extend (\x. frag_cmul k (f x)) c =
      frag_cmul k (frag_extend f c))`,
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN CONV_TAC SYM_CONV THEN
  REWRITE_TAC[] THEN
  (W(fun (_,w) -> MP_TAC(ISPEC (mk_abs(`c:A frag`,lhs w))
    FRAG_EXTEND_OF_LINEAR)) THEN
  REWRITE_TAC[FRAG_EXTEND_0; FRAG_EXTEND_SUB; FRAG_EXTEND_OF] THEN
  (ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN CONV_TAC FRAG_MODULE;
    DISCH_THEN(fun th -> REWRITE_TAC[th])])));;

(* the differential of a cone on iota_0 u and on iota_1 v:
   d (iota_0 u) = iota_0 (d u), d (iota_1 v) = iota_0 (phi v) - iota_1 (d v) *)
let CONE_DIFFERENTIAL_FRAG = prove
 (`!phi n u v.
     SND (complex_of (cone phi)) n
       (frag_extend (\x. frag_of (Con0 x)) u) =
     frag_extend (\x. frag_of (Con0 x))
       (SND (complex_of (map_target phi)) n u) /\
     SND (complex_of (cone phi)) n
       (frag_extend (\x. frag_of (Con1 x)) v) =
     frag_sub (frag_extend (\x. frag_of (Con0 x))
                (map_frag phi (n - &1) v))
              (frag_extend (\x. frag_of (Con1 x))
                (SND (complex_of (map_source phi)) (n - &1) v))`,
  REWRITE_TAC[SND_COMPLEX_OF; FRAG_EXTEND_CONSTRUCTOR; CONE_CLAUSES;
    CHAIN_OF_CONE_COMBINATION; map_frag; COMBINATION_ZERO;
    CHAIN_OF_SCALE_COMBINATION; FRAG_EXTEND_0; FRAG_EXTEND_NEG] THEN
  REWRITE_TAC[FRAG_MODULE `frag_add x frag_0:generator frag = x`;
    FRAG_MODULE `frag_add x (frag_neg y):generator
      frag = frag_sub x y`] THEN
  REWRITE_TAC[FRAG_EXTEND_POINTWISE; GSYM FRAG_EXTEND_FRAG_EXTEND]);;

(* valid_complex in terms of complex_member, differential and
   complex_of *)
let VALID_COMPLEX_DIFFERENTIAL = prove
 (`!c. valid_complex c <=>
       (!n g. complex_member c n g
              ==> combination_in (complex_member c) (n - &1)
                    (differential c n g)) /\
       (!n g. complex_member c n g
              ==> SND (complex_of c) (n - &1)
                    (chain_of (differential c n g)) = frag_0)`,
  MATCH_MP_TAC chain_complex_INDUCT THEN
  REWRITE_TAC[valid_complex; COMPLEX_MEMBER_CHCM; differential;
    SND_COMPLEX_OF]);;

(* the meaning of a map on C_n is additive on all chains *)
let MAP_FRAG_CLAUSES = prove
 (`!f n x y k.
     map_frag f n frag_0 = frag_0 /\
     map_frag f n (frag_add x y) =
     frag_add (map_frag f n x) (map_frag f n y) /\
     map_frag f n (frag_sub x y) =
     frag_sub (map_frag f n x) (map_frag f n y) /\
     map_frag f n (frag_neg x) = frag_neg (map_frag f n x) /\
     map_frag f n (frag_cmul k x) = frag_cmul k (map_frag f n x)`,
  REWRITE_TAC[map_frag; FRAG_EXTEND_0; FRAG_EXTEND_ADD; FRAG_EXTEND_SUB;
    FRAG_EXTEND_NEG; FRAG_EXTEND_CMUL]);;

(* the differential of the group complex is additive on all chains *)
let SND_COMPLEX_OF_CLAUSES = prove
 (`!c n x y k.
     SND (complex_of c) n frag_0 = frag_0 /\
     SND (complex_of c) n (frag_add x y) =
     frag_add (SND (complex_of c) n x) (SND (complex_of c) n y) /\
     SND (complex_of c) n (frag_sub x y) =
     frag_sub (SND (complex_of c) n x) (SND (complex_of c) n y) /\
     SND (complex_of c) n (frag_neg x) =
     frag_neg (SND (complex_of c) n x) /\
     SND (complex_of c) n (frag_cmul k x) =
     frag_cmul k (SND (complex_of c) n x)`,
  REWRITE_TAC[SND_COMPLEX_OF; FRAG_EXTEND_0; FRAG_EXTEND_ADD;
    FRAG_EXTEND_SUB; FRAG_EXTEND_NEG; FRAG_EXTEND_CMUL]);;

(* the first part of CONE_COMBINATION *)
let CONE_COMBINATION_IN = prove
 (`!m0 m1 n b a.
     combination_in m0 n b /\ combination_in m1 (n - &1) a
     ==> combination_in (cone_member m0 m1) n (cone_combination b a)`,
  MESON_TAC[CONE_COMBINATION]);;

(* ------------------------------------------------------------------------- *)
(* Theorem "Cones".                                                          *)
(* ------------------------------------------------------------------------- *)

(* the cone of a valid chain map between valid complexes is valid *)
let VALID_CONE = prove
 (`!phi. valid_chain_map phi /\ valid_complex (map_source phi) /\
         valid_complex (map_target phi)
         ==> valid_complex (cone phi)`,
  GEN_TAC THEN
    REWRITE_TAC[valid_chain_map; VALID_COMPLEX_DIFFERENTIAL] THEN
  STRIP_TAC THEN
  CONJ_TAC THEN REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN
    DISJ_CASES_THEN (X_CHOOSE_THEN `x:generator` SUBST_ALL_TAC)
    (MATCH_MP (CONJUNCT1(CONJUNCT2(CONJUNCT2 CONE_CLAUSES))) th)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[CONE_CLAUSES]) THEN
  REWRITE_TAC[CONE_CLAUSES] THENL
   [REWRITE_TAC[CONE_MEMBER] THEN MATCH_MP_TAC CONE_COMBINATION_IN THEN
    ASM_SIMP_TAC[INT_ARITH `(n - &1) - &1 = n - &2`; COMBINATION_ZERO];
    REWRITE_TAC[CONE_MEMBER] THEN MATCH_MP_TAC CONE_COMBINATION_IN THEN
    ASM_SIMP_TAC[COMBINATION_NEGATE] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[VALID_MAP_ALT]) THEN
    ASM_MESON_TAC[INT_ADD_RID];
    REWRITE_TAC[CHAIN_OF_CONE_COMBINATION; COMBINATION_ZERO;
      FRAG_EXTEND_0; SND_COMPLEX_OF_CLAUSES;
        CONE_DIFFERENTIAL_FRAG] THEN
    ASM_SIMP_TAC[FRAG_EXTEND_0; SND_COMPLEX_OF_CLAUSES] THEN
    CONV_TAC FRAG_MODULE;
    REWRITE_TAC[CHAIN_OF_CONE_COMBINATION; CHAIN_OF_SCALE_COMBINATION;
      SND_COMPLEX_OF_CLAUSES; CONE_DIFFERENTIAL_FRAG;
        MAP_FRAG_CLAUSES] THEN
    ASM_SIMP_TAC[FRAG_EXTEND_0; FRAG_EXTEND_NEG; SND_COMPLEX_OF_CLAUSES;
      GSYM SND_COMPLEX_OF] THEN
    CONV_TAC FRAG_MODULE]);;

(* valid_effective in terms of effective_complex and basis *)
let VALID_EFFECTIVE_ALT = prove
 (`!e. valid_effective e <=>
       valid_complex (effective_complex e) /\
       (!n. strictly_increasing (basis e n)) /\
       (!n g. MEM g (basis e n)
         <=> complex_member (effective_complex e) n g)`,
  MATCH_MP_TAC effective_chain_complex_INDUCT THEN
  REWRITE_TAC[valid_effective; effective_complex; basis]);;

(* the effective cone of a valid chain map between valid effective
   complexes is valid *)
let VALID_EFFECTIVE_CONE = prove
 (`!phi ea eb.
     valid_chain_map phi /\ valid_effective ea /\ valid_effective eb /\
     effective_complex ea = map_source phi /\
     effective_complex eb = map_target phi
     ==> valid_effective (effective_cone phi ea eb) /\
         effective_complex (effective_cone phi ea eb) = cone phi`,
  REPEAT GEN_TAC THEN REWRITE_TAC[VALID_EFFECTIVE_ALT] THEN
    STRIP_TAC THEN
  REWRITE_TAC[effective_cone; effective_chain_complex;
    effective_complex;
    GSYM VALID_EFFECTIVE_ALT] THEN
  REWRITE_TAC[GSYM effective_chain_complex] THEN
  MATCH_MP_TAC VALID_EFFECTIVE_CHAIN_COMPLEX THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VALID_CONE THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[MEM_APPEND; MEM_MAP] THEN
  EQ_TAC THENL
   [STRIP_TAC THEN ASM_REWRITE_TAC[CONE_CLAUSES] THEN ASM_MESON_TAC[];
    DISCH_THEN(fun th -> MP_TAC th THEN
      DISJ_CASES_THEN (X_CHOOSE_THEN `x:generator` SUBST1_TAC)
      (MATCH_MP (CONJUNCT1(CONJUNCT2(CONJUNCT2 CONE_CLAUSES))) th)) THEN
    REWRITE_TAC[CONE_CLAUSES; injectivity "generator";
      distinctness "generator"] THEN
    ASM_MESON_TAC[]]);;

(* the carrier of C_n contains 0 and the generators of C_n, and is
   closed under the operations of chains *)
let CARRIER_CLAUSES = prove
 (`!c n g x y k.
     (frag_0 IN group_carrier (FST (complex_of c) n)) /\
     (complex_member c n g
      ==> frag_of g IN group_carrier (FST (complex_of c) n)) /\
     (x IN group_carrier (FST (complex_of c) n) /\
      y IN group_carrier (FST (complex_of c) n)
      ==> frag_add x y IN group_carrier (FST (complex_of c) n) /\
          frag_sub x y IN group_carrier (FST (complex_of c) n)) /\
     (x IN group_carrier (FST (complex_of c) n)
      ==> frag_neg x IN group_carrier (FST (complex_of c) n) /\
          frag_cmul k x IN group_carrier (FST (complex_of c) n))`,
  REWRITE_TAC[CARRIER_COMPLEX_OF; IN_ELIM_THM; FRAG_SUPPORT_0;
    EMPTY_SUBSET; FRAG_SUPPORT_OF; SING_SUBSET] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
  MAP_EVERY (fun t -> MP_TAC(ISPECL [`x:generator frag`;
    `y:generator frag`]
    t)) [FRAG_SUPPORT_ADD; FRAG_SUPPORT_SUB] THEN
  MP_TAC(ISPEC `x:generator frag` FRAG_SUPPORT_NEG) THEN
  MP_TAC(ISPECL [`k:int`; `x:generator frag`] FRAG_SUPPORT_CMUL) THEN
  ASM SET_TAC[]);;

(* the differential of a valid complex maps C_n to C_(n-1) *)
let COMPLEX_OF_CARRIER = prove
 (`!c n x. valid_complex c /\ x IN group_carrier (FST (complex_of c) n)
           ==> SND (complex_of c) n x IN
               group_carrier (FST (complex_of c) (n - &1))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`SND(complex_of c)`; `FST(complex_of c)`]
    group_complex)
  THEN REWRITE_TAC[PAIR] THEN
    ASM_SIMP_TAC[GROUP_COMPLEX_COMPLEX_OF] THEN
  REWRITE_TAC[group_homomorphism] THEN ASM SET_TAC[]);;

(* the meaning of a valid map maps C_n to D_(n+k) *)
let MAP_FRAG_CARRIER = prove
 (`!m n x. valid_map m /\
           x IN group_carrier (FST (complex_of (map_source m)) n)
           ==> map_frag m n x IN
               group_carrier (FST (complex_of (map_target m))
                 (n + map_degree m))`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `n:int` o MATCH_MP
    MAP_FRAG_HOMOMORPHISM) THEN
  REWRITE_TAC[group_homomorphism] THEN ASM SET_TAC[]);;

(* the identities of a valid reduction (Rdct c d f g h) on the
   carriers, written as rewrites: f, g, h and the differentials map
   carriers to carriers, f and g commute with the differentials,
   d h = 1 - g f - h d, f g = 1, f h = 0, h g = 0 and h h = 0; the
   statements about h take its degree m and m + 1 = n apart, so that
   they also apply in degrees such as n - 1 *)
let REDUCTION_REWRITES_CARRIER = prove
 (`!c d f g h.
     valid_reduction (Rdct c d f g h)
     ==> (!n x. x IN group_carrier (FST (complex_of c) n)
                ==> map_frag f n x IN group_carrier (FST
                  (complex_of d) n))
         /\
         (!n x. x IN group_carrier (FST (complex_of d) n)
                ==> map_frag g n x IN group_carrier (FST
                  (complex_of c) n))
         /\
         (!m n x. m + &1 = n /\
                  x IN group_carrier (FST (complex_of c) m)
                  ==> map_frag h m x IN
                      group_carrier (FST (complex_of c) n)) /\
         (!n x. x IN group_carrier (FST (complex_of c) n)
                ==> SND (complex_of c) n x IN
                    group_carrier (FST (complex_of c) (n - &1))) /\
         (!n x. x IN group_carrier (FST (complex_of d) n)
                ==> SND (complex_of d) n x IN
                    group_carrier (FST (complex_of d) (n - &1))) /\
         (!n x. x IN group_carrier (FST (complex_of c) n)
                ==> SND (complex_of d) n (map_frag f n x) =
                    map_frag f (n - &1) (SND (complex_of c) n x)) /\
         (!n x. x IN group_carrier (FST (complex_of d) n)
                ==> SND (complex_of c) n (map_frag g n x) =
                    map_frag g (n - &1) (SND (complex_of d) n x)) /\
         (!m n x. m + &1 = n /\
                  x IN group_carrier (FST (complex_of c) m)
                  ==> SND (complex_of c) n (map_frag h m x) =
                      frag_sub (frag_sub x (map_frag g m
                        (map_frag f m x)))
                        (map_frag h (m - &1) (SND (complex_of c) m x)))
         /\
         (!n x. x IN group_carrier (FST (complex_of d) n)
                ==> map_frag f n (map_frag g n x) = x) /\
         (!m n x. m + &1 = n /\
                  x IN group_carrier (FST (complex_of c) m)
                  ==> map_frag f n (map_frag h m x) = frag_0) /\
         (!n x. x IN group_carrier (FST (complex_of d) n)
                ==> map_frag h n (map_frag g n x) = frag_0) /\
         (!m n x. m + &1 = n /\
                  x IN group_carrier (FST (complex_of c) m)
                  ==> map_frag h n (map_frag h m x) = frag_0)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_UNWIND_THM1] THEN
  REWRITE_TAC[valid_reduction; VALID_CHAIN_MAP_ALT] THEN
    STRIP_TAC THEN
  MAP_EVERY (fun m -> MP_TAC(ISPEC m MAP_FRAG_CARRIER))
    [`f:linear_map`; `g:linear_map`; `h:linear_map`] THEN
  ASM_REWRITE_TAC[INT_ADD_RID] THEN REPEAT DISCH_TAC THEN
  ASM_SIMP_TAC[COMPLEX_OF_CARRIER] THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check
    (is_var o rhs o concl))) THEN
  ASM_SIMP_TAC[] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(MESON[FRAG_MODULE
    `frag_sub (frag_add a b) b = a:generator frag`]
    `frag_add a b = c ==> a = frag_sub c (b:generator frag)`) THEN
  ASM_SIMP_TAC[]);;

(* the composite of chain maps, plain or memoized, is a chain map, and
   its meaning is the composite of the meanings *)
let VALID_CHAIN_MAP_COMPOSE = prove
 (`!g f. valid_chain_map f /\ valid_chain_map g /\
         valid_complex (map_source f) /\ map_source g = map_target f
         ==> valid_chain_map (compose_maps g f) /\
             map_source (compose_maps g f) = map_source f /\
             map_target (compose_maps g f) = map_target g /\
             (!n x. x IN group_carrier (FST (complex_of
                      (map_source f)) n)
                    ==> map_frag (compose_maps g f) n x =
                        map_frag g n (map_frag f n x)) /\
             valid_chain_map (compose_maps_memoized g f) /\
             map_source (compose_maps_memoized g f) = map_source f /\
             map_target (compose_maps_memoized g f) = map_target g /\
             (!n x. x IN group_carrier (FST (complex_of
                      (map_source f)) n)
                    ==> map_frag (compose_maps_memoized g f) n x =
                        map_frag g n (map_frag f n x))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[VALID_CHAIN_MAP_ALT] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`g:linear_map`; `f:linear_map`] VALID_COMPOSE_MAPS) THEN
  MP_TAC(SPECL [`g:linear_map`; `f:linear_map`]
    VALID_COMPOSE_MAPS_MEMOIZED) THEN
  ASM_REWRITE_TAC[INT_ADD_RID] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC)
  THEN
  MP_TAC(ISPEC `f:linear_map` MAP_FRAG_CARRIER) THEN
  ASM_REWRITE_TAC[INT_ADD_RID] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[COMPLEX_OF_CARRIER]);;

(* iota_0 maps B_n and iota_1 maps A_(n-1) into the carrier of
   (cone phi)_n, for phi : A -> B *)
let CONE_CARRIER_CLAUSES = prove
 (`!phi n u v.
     (u IN group_carrier (FST (complex_of (map_target phi)) n)
      ==> frag_extend (\x. frag_of (Con0 x)) u IN
          group_carrier (FST (complex_of (cone phi)) n)) /\
     (v IN group_carrier (FST (complex_of (map_source phi)) (n - &1))
      ==> frag_extend (\x. frag_of (Con1 x)) v IN
          group_carrier (FST (complex_of (cone phi)) n))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[CARRIER_COMPLEX_OF; IN_ELIM_THM] THEN
  CONJ_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC FRAG_SUPPORT_FRAG_EXTEND_SUBSET THENL
   [EXISTS_TAC `{g | complex_member (map_target phi) n g}`;
    EXISTS_TAC `{g | complex_member (map_source phi) (n - &1) g}`] THEN
  ASM_REWRITE_TAC[IN_ELIM_THM; FRAG_SUPPORT_OF; SING_SUBSET;
    CONE_CLAUSES]);;

(* a property of the chains of (cone phi)_n holds when it holds for
   0, is closed under subtraction, and holds for iota_0 of the chains
   of B_n and iota_1 of the chains of A_(n-1) *)
let CONE_CARRIER_INDUCT = prove
 (`!phi n P.
     P frag_0 /\ (!x y. P x /\ P y ==> P (frag_sub x y)) /\
     (!u. u IN group_carrier (FST (complex_of (map_target phi)) n)
          ==> P (frag_extend (\x. frag_of (Con0 x)) u)) /\
     (!v. v IN group_carrier (FST (complex_of (map_source
       phi)) (n - &1))
          ==> P (frag_extend (\x. frag_of (Con1 x)) v))
     ==> !x. x IN group_carrier (FST (complex_of (cone phi))
       n) ==> P x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[CARRIER_COMPLEX_OF; IN_ELIM_THM] THEN
  MATCH_MP_TAC FRAG_INDUCTION THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
  X_GEN_TAC `h:generator` THEN
  DISCH_THEN(fun th -> MP_TAC th THEN STRIP_ASSUME_TAC(MATCH_MP
      (CONJUNCT1(CONJUNCT2(CONJUNCT2 CONE_CLAUSES))) th)) THEN
  ASM_REWRITE_TAC[CONE_CLAUSES] THEN DISCH_TAC THEN
  FIRST_ASSUM(fun th -> MP_TAC(SPEC `frag_of (x:generator)` th) THEN
    REWRITE_TAC[FRAG_EXTEND_OF] THEN DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC(CONJUNCT1(CONJUNCT2(SPEC_ALL CARRIER_CLAUSES))) THEN
    ASM_REWRITE_TAC[] THEN NO_TAC));;

(* the meaning of cone_triangle_map with diagonal m0, m1 and corner p:
   iota_0 u goes to iota_0 (m0 u), iota_1 v to iota_0 (p v) +
   iota_1 (m1 v) *)
let CONE_TRIANGLE_FRAG = prove
 (`!s t m0 m1 p n u v.
     map_frag (cone_triangle_map s t m0 m1 p) n
       (frag_extend (\x. frag_of (Con0 x)) u) =
     frag_extend (\x. frag_of (Con0 x)) (map_frag m0 n u) /\
     map_frag (cone_triangle_map s t m0 m1 p) n
       (frag_extend (\x. frag_of (Con1 x)) v) =
     frag_add (frag_extend (\x. frag_of (Con0 x))
                 (map_frag p (n - &1) v))
              (frag_extend (\x. frag_of (Con1 x))
                 (map_frag m1 (n - &1) v))`,
  REWRITE_TAC[cone_triangle_map; LET_DEF; LET_END_DEF;
    map_on_generators;
    map_frag; APPLY_MAP_ACTION; FRAG_EXTEND_CONSTRUCTOR] THEN
  CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN
  REWRITE_TAC[CHAIN_OF_CONE_COMBINATION; COMBINATION_ZERO;
    FRAG_EXTEND_0;
    FRAG_MODULE `frag_add x frag_0 = x:generator frag`] THEN
  REWRITE_TAC[FRAG_EXTEND_POINTWISE; GSYM FRAG_EXTEND_FRAG_EXTEND]);;

(* cone_triangle_map of valid maps m0 : B -> B', m1 : A -> A' of the
   same degree k and p : A -> B' of degree k + 1 is a valid map of
   degree k from cone psi to cone phi (psi : A -> B, phi : A' -> B') *)
let VALID_CONE_TRIANGLE_MAP = prove
 (`!psi phi m0 m1 p.
     valid_map m0 /\ valid_map m1 /\ valid_map p /\
     map_source m0 = map_target psi /\ map_target m0 = map_target phi /\
     map_source m1 = map_source psi /\ map_target m1 = map_source phi /\
     map_source p = map_source psi /\ map_target p = map_target phi /\
     map_degree m1 = map_degree m0 /\ map_degree p = map_degree m0 + &1
     ==> valid_map (cone_triangle_map (cone psi) (cone phi) m0 m1 p) /\
         map_source (cone_triangle_map (cone psi) (cone phi) m0 m1 p) =
         cone psi /\
         map_target (cone_triangle_map (cone psi) (cone phi) m0 m1 p) =
         cone phi /\
         map_degree (cone_triangle_map (cone psi) (cone phi) m0 m1 p) =
         map_degree m0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `m0:linear_map` VALID_MAP_ALT) THEN
  MP_TAC(ISPEC `m1:linear_map` VALID_MAP_ALT) THEN
  MP_TAC(ISPEC `p:linear_map` VALID_MAP_ALT) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[cone_triangle_map; LET_DEF; LET_END_DEF] THEN
  REWRITE_TAC[map_on_generators; map_source; map_target;
    map_degree] THEN
  REWRITE_TAC[GSYM map_on_generators] THEN
  MATCH_MP_TAC VALID_MAP_ON_GENERATORS THEN
  X_GEN_TAC `n:int` THEN X_GEN_TAC `g:generator` THEN
  DISCH_THEN(fun th -> MP_TAC th THEN STRIP_ASSUME_TAC(MATCH_MP
      (CONJUNCT1(CONJUNCT2(CONJUNCT2 CONE_CLAUSES))) th)) THEN
  ASM_REWRITE_TAC[CONE_CLAUSES] THEN DISCH_TAC THEN
  CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN
  REWRITE_TAC[CONE_MEMBER] THEN MATCH_MP_TAC CONE_COMBINATION_IN THEN
  ASM_SIMP_TAC[COMBINATION_ZERO] THEN CONJ_TAC THENL
   [SUBST1_TAC(INT_ARITH
      `n + map_degree m0 = (n - &1) + map_degree m0 + &1`);
    SUBST1_TAC(INT_ARITH
      `(n + map_degree m0) - &1 = (n - &1) + map_degree m0`)] THEN
  ASM_SIMP_TAC[]);;

(* cone_diagonal_map of valid maps m0 : B -> B', m1 : A -> A' of the
   same degree is a valid map from cone psi to cone phi (psi : A -> B,
   phi : A' -> B'), with the meaning diag(m0, m1) *)
let VALID_CONE_DIAGONAL_MAP = prove
 (`!psi phi m0 m1.
     valid_map m0 /\ valid_map m1 /\
     map_source m0 = map_target psi /\ map_target m0 = map_target phi /\
     map_source m1 = map_source psi /\ map_target m1 = map_source phi /\
     map_degree m1 = map_degree m0
     ==> valid_map (cone_diagonal_map (cone psi) (cone phi) m0 m1) /\
         map_source (cone_diagonal_map (cone psi) (cone phi) m0 m1) =
         cone psi /\
         map_target (cone_diagonal_map (cone psi) (cone phi) m0 m1) =
         cone phi /\
         map_degree (cone_diagonal_map (cone psi) (cone phi) m0 m1) =
         map_degree m0 /\
         (!n u.
            u IN group_carrier (FST (complex_of (map_target psi)) n)
            ==> map_frag (cone_diagonal_map (cone psi) (cone
              phi) m0 m1) n
                  (frag_extend (\x. frag_of (Con0 x)) u) =
                frag_extend (\x. frag_of (Con0 x)) (map_frag m0 n u)) /\
         (!n v.
            v IN group_carrier (FST (complex_of (map_source
              psi)) (n - &1))
            ==> map_frag (cone_diagonal_map (cone psi) (cone
              phi) m0 m1) n
                  (frag_extend (\x. frag_of (Con1 x)) v) =
                frag_extend (\x. frag_of (Con1 x))
                  (map_frag m1 (n - &1) v))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `m0:linear_map` VALID_MAP_ALT) THEN
  MP_TAC(ISPEC `m1:linear_map` VALID_MAP_ALT) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[cone_diagonal_map] THEN
  REWRITE_TAC[map_on_combinations; map_source; map_target;
    map_degree] THEN
  REWRITE_TAC[GSYM map_on_combinations] THEN
  MP_TAC(ISPECL [`cone psi`; `cone phi`; `map_degree m0`;
    `\x. let (y,z) = split_cone_combination x in
         cone_combination (apply_map m0 y) (apply_map m1 z)`;
    `\n. frag_extend (\g. match g with
           Con0 x -> frag_extend (\x. frag_of (Con0 x))
                       (map_frag m0 n (frag_of x))
         | Con1 x -> frag_extend (\x. frag_of (Con1 x))
                       (map_frag m1 (n - &1) (frag_of x))
         | _ -> frag_0)`] VALID_MAP_ON_COMBINATIONS_LINEAR) THEN
  REWRITE_TAC[FRAG_EXTEND_0; FRAG_EXTEND_SUB] THEN
  SUBGOAL_THEN
   `(!n u. frag_extend (\g. match g with
           Con0 x -> frag_extend (\x. frag_of (Con0 x))
                       (map_frag m0 n (frag_of x))
         | Con1 x -> frag_extend (\x. frag_of (Con1 x))
                       (map_frag m1 (n - &1) (frag_of x))
         | _ -> frag_0) (frag_extend (\x. frag_of (Con0 x)) u) =
         frag_extend (\x. frag_of (Con0 x)) (map_frag m0 n u)) /\
    (!n v. frag_extend (\g. match g with
           Con0 x -> frag_extend (\x. frag_of (Con0 x))
                       (map_frag m0 n (frag_of x))
         | Con1 x -> frag_extend (\x. frag_of (Con1 x))
                       (map_frag m1 (n - &1) (frag_of x))
         | _ -> frag_0) (frag_extend (\x. frag_of (Con1 x)) v) =
         frag_extend (\x. frag_of (Con1 x)) (map_frag m1 (n - &1) v))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[FRAG_EXTEND_CONSTRUCTOR] THEN
    CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN
    REWRITE_TAC[map_frag; FRAG_EXTEND_OF; GSYM FRAG_EXTEND_FRAG_EXTEND];
    ALL_TAC] THEN
  ANTS_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[CONE_MEMBER] THEN DISCH_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
      (CONJUNCT1 SPLIT_CONE_COMBINATION)) THEN
    MAP_EVERY ABBREV_TAC [`b = FST (split_cone_combination x)`;
      `a = SND (split_cone_combination x)`] THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o
      check (fun th -> rhs(concl th) = `x:combination`)) THEN
    SUBGOAL_THEN `split_cone_combination (cone_combination b a) = (b,a)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC(CONJUNCT2 SPLIT_CONE_COMBINATION) THEN
      MAP_EVERY EXISTS_TAC [`complex_member (map_target psi)`;
        `complex_member (map_source psi)`; `n:int`] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
    CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN
    REWRITE_TAC[CHAIN_OF_CONE_COMBINATION; FRAG_EXTEND_ADD] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONE_COMBINATION_IN THEN
      SUBST1_TAC(INT_ARITH
        `(n + map_degree m0) - &1 = (n - &1) + map_degree m0`) THEN
      ASM_MESON_TAC[];
      BINOP_TAC THEN AP_TERM_TAC THEN ASM_MESON_TAC[]];
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THEN REPEAT GEN_TAC
    THENL
     [DISCH_THEN(MP_TAC o MATCH_MP
        (CONJUNCT1(SPEC_ALL CONE_CARRIER_CLAUSES)));
      DISCH_THEN(MP_TAC o MATCH_MP
        (CONJUNCT2(SPEC_ALL CONE_CARRIER_CLAUSES)))] THEN
    REWRITE_TAC[CARRIER_COMPLEX_OF; IN_ELIM_THM] THEN ASM_SIMP_TAC[]]);;

(* the left reduction of cone_efhm: for reductions (lf1, lg1, lh1)
   from the source of psi to the source of phi and (lf0, lg0, lh0)
   from the target of psi to the target of phi, with psi = lg0 phi lf1,
   f = diag(lf0, lf1), g = diag(lg0, lg1) and h = diag(lh0, -lh1) form
   a reduction from cone psi to cone phi *)
let CONE_LEFT_REDUCTION = prove
 (`!phi psi lf1 lg1 lh1 lf0 lg0 lh0.
     valid_chain_map phi /\ valid_chain_map psi /\
     valid_reduction (Rdct (map_source psi) (map_source phi) lf1
       lg1 lh1) /\
     valid_reduction (Rdct (map_target psi) (map_target phi) lf0
       lg0 lh0) /\
     (!n x. x IN group_carrier (FST (complex_of (map_source psi)) n)
            ==> map_frag psi n x =
                map_frag lg0 n (map_frag phi n (map_frag lf1 n x)))
     ==> valid_reduction
           (Rdct (cone psi) (cone phi)
              (cone_diagonal_map (cone psi) (cone phi) lf0 lf1)
              (cone_diagonal_map (cone phi) (cone psi) lg0 lg1)
              (cone_diagonal_map (cone psi) (cone psi) lh0
                 (negate_map lh1)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`map_source psi`; `map_source phi`; `lf1:linear_map`;
    `lg1:linear_map`; `lh1:linear_map`] REDUCTION_REWRITES_CARRIER) THEN
  MP_TAC(SPECL [`map_target psi`; `map_target phi`; `lf0:linear_map`;
    `lg0:linear_map`; `lh0:linear_map`] REDUCTION_REWRITES_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[valid_reduction]) THEN
  REPEAT(FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC o
    check (is_conj o concl))) THEN
  SUBGOAL_THEN `valid_map lf0 /\ map_degree lf0 = &0 /\
    valid_map lg0 /\ map_degree lg0 = &0 /\
    valid_map lf1 /\ map_degree lf1 = &0 /\
    valid_map lg1 /\ map_degree lg1 = &0 /\
    valid_map phi /\ map_degree phi = &0` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[valid_chain_map]; ALL_TAC] THEN
  MP_TAC(ISPEC `phi:linear_map` MAP_FRAG_CARRIER) THEN
  ASM_REWRITE_TAC[INT_ADD_RID] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!n x. x IN group_carrier (FST (complex_of (map_source psi)) n)
          ==> map_frag lg0 n (map_frag phi n (map_frag lf1 n x)) IN
              group_carrier (FST (complex_of (map_target psi)) n)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPEC `lh1:linear_map` VALID_NEGATE_MAP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`psi:linear_map`; `phi:linear_map`; `lf0:linear_map`;
    `lf1:linear_map`] VALID_CONE_DIAGONAL_MAP) THEN
  MP_TAC(SPECL [`phi:linear_map`; `psi:linear_map`; `lg0:linear_map`;
    `lg1:linear_map`] VALID_CONE_DIAGONAL_MAP) THEN
  MP_TAC(SPECL [`psi:linear_map`; `psi:linear_map`; `lh0:linear_map`;
    `negate_map lh1`] VALID_CONE_DIAGONAL_MAP) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  MP_TAC(SPEC `psi:linear_map` VALID_CONE) THEN
  MP_TAC(SPEC `phi:linear_map` VALID_CONE) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  REWRITE_TAC[valid_reduction; VALID_CHAIN_MAP_ALT] THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN GEN_TAC THEN
  (MATCH_MP_TAC CONE_CARRIER_INDUCT THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[MAP_FRAG_CLAUSES; SND_COMPLEX_OF_CLAUSES] THEN
    CONV_TAC FRAG_MODULE;
    REWRITE_TAC[MAP_FRAG_CLAUSES; SND_COMPLEX_OF_CLAUSES] THEN
    SIMP_TAC[] THEN CONV_TAC FRAG_MODULE;
    ALL_TAC; ALL_TAC]) THEN
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[CONE_DIFFERENTIAL_FRAG; MAP_FRAG_CLAUSES;
    SND_COMPLEX_OF_CLAUSES; FRAG_EXTEND_0; FRAG_EXTEND_ADD;
    FRAG_EXTEND_SUB; FRAG_EXTEND_NEG; CARRIER_CLAUSES;
    INT_ARITH `(n + &1) - &1 = n /\ (n - &1) + &1 = n`] THEN
  CONV_TAC FRAG_MODULE);;

(* the right reduction of cone_efhm: for reductions (rf1, rg1, rh1)
   from the source of psi to the source of ephi and (rf0, rg0, rh0)
   from the target of psi to the target of ephi, with ephi =
   rf0 psi rg1, the triangular maps with the diagonals (rf0, rf1),
   (rg0, rg1), (rh0, -rh1) and the corners rf0 psi rh1,
   -rh0 psi rg1, rh0 psi rh1 form a reduction from cone psi to
   cone ephi *)
let CONE_RIGHT_REDUCTION = prove
 (`!psi ephi rf1 rg1 rh1 rf0 rg0 rh0.
     valid_chain_map psi /\ valid_chain_map ephi /\
     valid_reduction (Rdct (map_source psi) (map_source ephi)
       rf1 rg1 rh1)
     /\
     valid_reduction (Rdct (map_target psi) (map_target ephi)
       rf0 rg0 rh0)
     /\
     (!n x. x IN group_carrier (FST (complex_of (map_source ephi)) n)
            ==> map_frag ephi n x =
                map_frag rf0 n (map_frag psi n (map_frag rg1 n x)))
     ==> valid_reduction
           (Rdct (cone psi) (cone ephi)
              (cone_triangle_map (cone psi) (cone ephi) rf0 rf1
                 (compose_maps rf0 (compose_maps psi rh1)))
              (cone_triangle_map (cone ephi) (cone psi) rg0 rg1
                 (negate_map (compose_maps rh0 (compose_maps psi rg1))))
              (cone_triangle_map (cone psi) (cone psi) rh0
                 (negate_map rh1)
                 (compose_maps rh0 (compose_maps psi rh1))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`map_source psi`; `map_source ephi`; `rf1:linear_map`;
    `rg1:linear_map`; `rh1:linear_map`] REDUCTION_REWRITES_CARRIER) THEN
  MP_TAC(SPECL [`map_target psi`; `map_target ephi`; `rf0:linear_map`;
    `rg0:linear_map`; `rh0:linear_map`] REDUCTION_REWRITES_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[valid_reduction]) THEN
  REPEAT(FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC o
    check (is_conj o concl))) THEN
  SUBGOAL_THEN `valid_map rf0 /\ map_degree rf0 = &0 /\
    valid_map rg0 /\ map_degree rg0 = &0 /\
    valid_map rf1 /\ map_degree rf1 = &0 /\
    valid_map rg1 /\ map_degree rg1 = &0 /\
    valid_map psi /\ map_degree psi = &0 /\
    valid_map ephi /\ map_degree ephi = &0` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[valid_chain_map]; ALL_TAC] THEN
  MP_TAC(ISPEC `psi:linear_map` VALID_CHAIN_MAP_ALT) THEN
  MP_TAC(ISPEC `psi:linear_map` MAP_FRAG_CARRIER) THEN
  ASM_REWRITE_TAC[INT_ADD_RID] THEN REPEAT DISCH_TAC THEN
  MP_TAC(ISPEC `rh1:linear_map` VALID_NEGATE_MAP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`psi:linear_map`; `rh1:linear_map`] VALID_COMPOSE_MAPS)
  THEN MP_TAC(ISPECL [`psi:linear_map`; `rg1:linear_map`]
    VALID_COMPOSE_MAPS) THEN
  ASM_REWRITE_TAC[INT_ADD_RID] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC)
  THEN
  MP_TAC(ISPECL [`rf0:linear_map`; `compose_maps psi rh1`]
    VALID_COMPOSE_MAPS) THEN
  MP_TAC(ISPECL [`rh0:linear_map`; `compose_maps psi rh1`]
    VALID_COMPOSE_MAPS) THEN
  MP_TAC(ISPECL [`rh0:linear_map`; `compose_maps psi rg1`]
    VALID_COMPOSE_MAPS) THEN
  ASM_REWRITE_TAC[INT_ADD_RID; INT_ADD_LID] THEN
  REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPEC `compose_maps rh0 (compose_maps psi rg1)`
    VALID_NEGATE_MAP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`psi:linear_map`; `ephi:linear_map`; `rf0:linear_map`;
    `rf1:linear_map`; `compose_maps rf0 (compose_maps psi rh1)`]
    VALID_CONE_TRIANGLE_MAP) THEN
  MP_TAC(SPECL [`ephi:linear_map`; `psi:linear_map`; `rg0:linear_map`;
    `rg1:linear_map`;
    `negate_map (compose_maps rh0 (compose_maps psi rg1))`]
    VALID_CONE_TRIANGLE_MAP) THEN
  MP_TAC(SPECL [`psi:linear_map`; `psi:linear_map`; `rh0:linear_map`;
    `negate_map rh1`; `compose_maps rh0 (compose_maps psi rh1)`]
    VALID_CONE_TRIANGLE_MAP) THEN
  ASM_REWRITE_TAC[INT_ADD_RID; INT_ADD_LID] THEN
  REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  MP_TAC(SPEC `psi:linear_map` VALID_CONE) THEN
  MP_TAC(SPEC `ephi:linear_map` VALID_CONE) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  REWRITE_TAC[valid_reduction; VALID_CHAIN_MAP_ALT] THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN GEN_TAC THEN
  (MATCH_MP_TAC CONE_CARRIER_INDUCT THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[MAP_FRAG_CLAUSES; SND_COMPLEX_OF_CLAUSES] THEN
    CONV_TAC FRAG_MODULE;
    REWRITE_TAC[MAP_FRAG_CLAUSES; SND_COMPLEX_OF_CLAUSES] THEN
    SIMP_TAC[] THEN CONV_TAC FRAG_MODULE;
    ALL_TAC; ALL_TAC]) THEN
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[CONE_DIFFERENTIAL_FRAG; CONE_TRIANGLE_FRAG;
    MAP_FRAG_CLAUSES;
    SND_COMPLEX_OF_CLAUSES; FRAG_EXTEND_0; FRAG_EXTEND_ADD;
    FRAG_EXTEND_SUB; FRAG_EXTEND_NEG; CARRIER_CLAUSES;
    INT_ARITH `(n + &1) - &1 = n /\ (n - &1) + &1 = n`] THEN
  CONV_TAC FRAG_MODULE);;

(* the effective homology of the cone of a valid chain map, from valid
   effective homologies of its source and target, is valid *)
let VALID_CONE_EFHM = prove
 (`!phi efhm_a efhm_b.
     valid_chain_map phi /\ valid_complex (map_source phi) /\
     valid_complex (map_target phi) /\
     valid_efhm efhm_a /\ valid_efhm efhm_b /\
     efhm_complex efhm_a = map_source phi /\
     efhm_complex efhm_b = map_target phi
     ==> valid_efhm (cone_efhm (cone phi) phi efhm_a efhm_b) /\
         efhm_complex (cone_efhm (cone phi) phi efhm_a
           efhm_b) = cone phi`,
  GEN_TAC THEN
  MATCH_MP_TAC effective_homology_INDUCT THEN
  MATCH_MP_TAC equivalence_INDUCT THEN
  MATCH_MP_TAC reduction_INDUCT THEN
  MAP_EVERY X_GEN_TAC [`ta:chain_complex`; `ba:chain_complex`;
    `lf1:linear_map`; `lg1:linear_map`; `lh1:linear_map`] THEN
  MATCH_MP_TAC reduction_INDUCT THEN
  MAP_EVERY X_GEN_TAC [`ta':chain_complex`; `ea':chain_complex`;
    `rf1:linear_map`; `rg1:linear_map`; `rh1:linear_map`] THEN
  X_GEN_TAC `ea:effective_chain_complex` THEN
  MATCH_MP_TAC effective_homology_INDUCT THEN
  MATCH_MP_TAC equivalence_INDUCT THEN
  MATCH_MP_TAC reduction_INDUCT THEN
  MAP_EVERY X_GEN_TAC [`tb:chain_complex`; `bb:chain_complex`;
    `lf0:linear_map`; `lg0:linear_map`; `lh0:linear_map`] THEN
  MATCH_MP_TAC reduction_INDUCT THEN
  MAP_EVERY X_GEN_TAC [`tb':chain_complex`; `eb':chain_complex`;
    `rf0:linear_map`; `rg0:linear_map`; `rh0:linear_map`] THEN
  X_GEN_TAC `eb:effective_chain_complex` THEN
  REWRITE_TAC[cone_efhm; LET_DEF; LET_END_DEF] THEN
  CONV_TAC(TOP_DEPTH_CONV MATCH_CONV) THEN
  REWRITE_TAC[valid_efhm; valid_equivalence; efhm_complex;
    equivalence_left; equivalence_right; reduction_top;
    reduction_bottom] THEN
  STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check
    (is_var o lhs o concl))) THEN
  ABBREV_TAC `hphi = compose_maps_memoized lg0 (compose_maps
    phi lf1)` THEN
  ABBREV_TAC `ephi = compose_maps_memoized rf0 (compose_maps
    hphi rg1)` THEN
  MAP_EVERY (fun t -> MP_TAC(REWRITE_RULE[valid_reduction] (ASSUME t)))
   [`valid_reduction (Rdct ta' (map_source phi) lf1 lg1 lh1)`;
    `valid_reduction (Rdct ta' (effective_complex ea) rf1 rg1 rh1)`;
    `valid_reduction (Rdct tb' (map_target phi) lf0 lg0 lh0)`;
    `valid_reduction (Rdct tb' (effective_complex eb) rf0 rg0
      rh0)`] THEN
  REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`phi:linear_map`; `lf1:linear_map`]
    VALID_CHAIN_MAP_COMPOSE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`lg0:linear_map`; `compose_maps phi lf1`]
    VALID_CHAIN_MAP_COMPOSE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`hphi:linear_map`; `rg1:linear_map`]
    VALID_CHAIN_MAP_COMPOSE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`rf0:linear_map`; `compose_maps hphi rg1`]
    VALID_CHAIN_MAP_COMPOSE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(!n x. x IN group_carrier (FST (complex_of ta') n)
           ==> map_frag hphi n x =
               map_frag lg0 n (map_frag phi n (map_frag lf1 n x))) /\
    (!n x. x IN group_carrier (FST (complex_of
      (effective_complex ea)) n)
           ==> map_frag ephi n x =
               map_frag rf0 n (map_frag hphi n (map_frag rg1 n x)))`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(SPECL [`phi:linear_map`; `hphi:linear_map`; `lf1:linear_map`;
    `lg1:linear_map`; `lh1:linear_map`; `lf0:linear_map`;
    `lg0:linear_map`; `lh0:linear_map`] CONE_LEFT_REDUCTION) THEN
  MP_TAC(SPECL [`hphi:linear_map`; `ephi:linear_map`; `rf1:linear_map`;
    `rg1:linear_map`; `rh1:linear_map`; `rf0:linear_map`;
    `rg0:linear_map`; `rh0:linear_map`] CONE_RIGHT_REDUCTION) THEN
  MP_TAC(SPECL [`ephi:linear_map`; `ea:effective_chain_complex`;
    `eb:effective_chain_complex`] VALID_EFFECTIVE_CONE) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;
