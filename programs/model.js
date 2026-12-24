import{spell,decode,word,u32,hx}from"../contract/rv.js";const L1=[7,3,9,4,2],L2=[5,8,1],TOP=32764;const asm=(src,{base=0,fns=[],blank=[]}={})=>{const L3={},P2=[];let lab=null;for(let l of src.trim().split("\n")){l=l.trim();if(!l)continue;if(l.endsWith(":")){lab=l.slice(0,-1);L3[lab]=base+4*P2.length}else{P2.push({at:base+4*P2.length,text:l.replace(/^(\S+)\s+/,"$1 "),label:lab});lab=null}}let fn=fns.includes("main")||!fns.length?"main":fns[0];for(const q of P2){if(fns.includes(q.label))fn=q.label;q.fn=fn;const m=Object.fromEntries(blank.map(b=>[b,q.at]));q.w=spell(q.text,q.at,{...L3,...m})}P2.labels=L3;return P2};const run=(P2,{mem={},x0={},from=0,max=2e3,walk=0,until}={})=>{const m=new Map,H=new Map,tr=[],X=Array.from({length:32},(_,r2)=>[[0,x0[r2]??(r2===2?TOP:0)]]),x=X.map(q=>q[0][1]);const put=(a,v,k,n2)=>{for(let i=0;i<k;i++){const b=u32(v)>>>8*i&255,A2=u32(a+i);m.set(A2,b);if(!H.has(A2))H.set(A2,n2?[[0,0]]:[]);H.get(A2).push([n2,b])}},get=(a,k=4)=>{let v=0;for(let i=0;i<k;i++)v+=(m.get(u32(a+i))??0)*2**(8*i);return v};for(const q of P2)put(q.at,q.w,4,0);for(const[a,v]of Object.entries(mem))put(+a,v,4,0);let pc=from,end="max",n=0;while(n<max){if(until?.({pc,x,get,n})){end="until";break}if(pc&3){end="refused";break}const q=decode(get(pc)),S=v=>v|0;let y=null,next=pc+4,st=null,ld=null;n++;if(!q){if(!walk){n--;end="refused";break}tr.push({pc,q:null,next,rd:0,y:null,st,ld,taken:false});pc=next;continue}const a=x[q.rs1],b=q.type==="R"||q.type==="B"||q.type==="S"?x[q.rs2]:q.imm;switch(q.name){case"add":case"addi":y=S(a+b);break;case"sub":y=S(a-b);break;case"slli":y=S(a<<b);break;case"lw":ld=u32(a+q.imm);y=S(get(ld));break;case"lbu":ld=u32(a+q.imm);y=get(ld,1);break;case"sw":case"sb":{const k=q.name==="sw"?4:1;st=[u32(a+q.imm),k===4?b:b&255,k];put(st[0],b,k,n);break}case"beq":if(a===b)next=pc+q.imm;break;case"bne":if(a!==b)next=pc+q.imm;break;case"blt":if(a<b)next=pc+q.imm;break;case"bge":if(a>=b)next=pc+q.imm;break;case"bltu":if(u32(a)<u32(b))next=pc+q.imm;break;case"bgeu":if(u32(a)>=u32(b))next=pc+q.imm;break;case"jal":y=pc+4;next=pc+q.imm;break;case"jalr":y=pc+4;next=u32(a+q.imm)&~1;break;default:throw Error("run: "+q.name)}if(y!==null&&q.rd){x[q.rd]=y;X[q.rd].push([n,y])}tr.push({pc,q,next,rd:y!==null?q.rd:0,y,st,ld,taken:next!==pc+4});if(next===pc){end="rest";break}pc=next}const look=(L3,n2)=>{if(!L3)return 0;let a=0,b=L3.length-1;while(a<b){const c=a+b+1>>1;if(L3[c][0]<=n2)a=c;else b=c-1}return L3[a][1]},byte=(n2,a)=>look(H.get(u32(a)),n2);return{P:P2,tr,N:tr.length,end,pc,x:(n2,r2)=>r2?look(X[r2],n2):0,byte,at:(n2,a)=>byte(n2,a)+byte(n2,a+1)*256+byte(n2,a+2)*65536+byte(n2,a+3)*16777216|0,note:tr.length}};const LISTS=Object.fromEntries([...L1.map((v,i)=>[256+4*i,v]),...L2.map((v,i)=>[276+4*i,v])]),END="\nend:\njal x0, end\n";const SUMF=`addi x7, x0, 0
loop:
lw x28, 0(x10)
add x7, x7, x28
addi x10, x10, 4
addi x11, x11, -1
bne x11, x0, loop
addi x10, x7, 0
`,RET="jalr x0, 0(x1)\n";const TWO=(jump,l1="",l2="")=>`addi x10, x0, 0x100
addi x11, x0, 5
${jump}
${l1}sw x10, 0x120(x0)
addi x10, x0, 0x114
addi x11, x0, 3
${jump}
${l2}sw x10, 0x124(x0)${END}sum:
`+SUMF;const MAIN=`addi x10, x0, 0x100
addi x11, x0, 5
addi x12, x0, 0x120
jal x1, report
addi x10, x0, 0x114
addi x11, x0, 3
addi x12, x0, 0x124
jal x1, report${END}report:
`,S1="sum:\n"+SUMF+RET,A={fns:["main","report","sum","text","divide","add","make","ask","copy","other","sumc"]};const KEPTR="addi x2, x2, -16\nsw x1, 12(x2)\njal x1, sum\nsw x10, 0(x12)\nlw x1, 12(x2)\naddi x2, x2, 16\n"+RET,REP8="addi x2, x2, -16\nsw x1, 12(x2)\nsw x8, 8(x2)\naddi x8, x12, 0\njal x1, sum\nsw x10, 0(x8)\nlw x8, 8(x2)\nlw x1, 12(x2)\naddi x2, x2, 16\n"+RET;const REC=`addi x10, x0, 0x100
addi x11, x0, 5
jal x1, add
sw x10, 0x120(x0)${END}add:
bne x11, x0, more
addi x10, x0, 0
${RET}more:
addi x2, x2, -16
sw x1, 12(x2)
lw x28, 0(x10)
sw x28, 8(x2)
addi x10, x10, 4
addi x11, x11, -1
jal x1, add
lw x28, 8(x2)
add x10, x10, x28
lw x1, 12(x2)
addi x2, x2, 16
${RET}`;const ASK="ask:\nlw x5, 0x1FC(x0)\nadd x6, x5, x10\nsw x6, 0x1FC(x0)\naddi x10, x5, 0\n"+RET,COPYL="lw x28, 0(x5)\nsw x28, 0(x6)\naddi x5, x5, 4\naddi x6, x6, 4\naddi x7, x7, -1\nbne x7, x0, next\n";const CSRC=`sumc:
addi x7, x0, 0
addi x5, x0, 0
test:
bge x5, x11, out
slli x6, x5, 2
add x6, x10, x6
lw x28, 0(x6)
add x7, x7, x28
addi x5, x5, 1
jal x0, test
out:
addi x10, x7, 0
${RET}`,F1=`addi x10, x0, 0x100
addi x11, x0, 5
jal x1, sum
sw x10, 0x120(x0)${END}`;const idx=i=>`addi x5, x0, ${i}
slli x6, x5, 2
addi x6, x6, 0x100
lw x28, 0(x6)${END}`;const P={sum:asm(`addi x5, x0, 0x40
addi x6, x0, 5
addi x7, x0, 0
loop:
lw x28, 0(x5)
add x7, x7, x28
addi x5, x5, 4
addi x6, x6, -1
bne x6, x0, loop
sw x7, 0x54(x0)${END}`),largest:asm(`addi x5, x0, 0x100
addi x6, x0, 5
lw x7, 0(x5)
loop:
lw x28, 0(x5)
bge x7, x28, skip
addi x7, x28, 0
skip:
addi x5, x5, 4
addi x6, x6, -1
bne x6, x0, loop
sw x7, 0x120(x0)${END}`),three:asm(`lw x7, 0x120(x0)
add x7, x7, x28
sw x7, 0x120(x0)${END}`),idx2:asm(idx(2)),idx5:asm(idx(5)),ptrA:asm(`lw x5, 0x180(x0)
addi x5, x5, 4
sw x5, 0x180(x0)${END}`),ptrB:asm(`lw x5, 0x180(x0)
lw x6, 0(x5)
addi x6, x6, 4
sw x6, 0(x5)${END}`),text:asm(`lw x10, 0x120(x0)
addi x8, x0, 0x123
sb x0, 0(x8)
digit:
addi x5, x0, 0
addi x6, x0, 10
again:
bltu x10, x6, done
addi x10, x10, -10
addi x5, x5, 1
jal x0, again
done:
addi x10, x10, 48
addi x8, x8, -1
sb x10, 0(x8)
addi x10, x5, 0
bne x10, x0, digit${END}`),copied:asm([[256,5,288],[276,3,292]].map(([a,n,o],i)=>`addi x10, x0, ${hx(a)}
addi x11, x0, ${n}
addi x7, x0, 0
l${i}:
lw x28, 0(x10)
add x7, x7, x28
addi x10, x10, 4
addi x11, x11, -1
bne x11, x0, l${i}
sw x7, ${hx(o)}(x0)`).join("\n")+END),fixed:asm(TWO("jal x0, sum","first:\n")+"jal x0, first",A),twice:asm(TWO("jal x1, sum")+RET,A),lost:asm(MAIN+"jal x1, sum\nsw x10, 0(x12)\n"+RET+S1,A),five:asm(MAIN+"addi x5, x1, 0\njal x1, sum\nsw x10, 0(x12)\njalr x0, 0(x5)\n"+S1,A),kept:asm(MAIN+KEPTR+S1,A),wreck:asm(MAIN+KEPTR.replace("sw x1, 12(x2)\n","sw x1, 12(x2)\naddi x28, x12, 0\n").replace("0(x12)","0(x28)")+S1,A),safe:asm(`addi x8, x0, 9
addi x10, x0, 0x100
addi x11, x0, 5
addi x12, x0, 0x120
jal x1, report${END}report:
`+REP8+S1,A),whole:asm(MAIN+`addi x2, x2, -16
sw x1, 12(x2)
sw x8, 8(x2)
addi x8, x12, 0
jal x1, sum
addi x11, x8, 0
jal x1, text
lw x8, 8(x2)
lw x1, 12(x2)
addi x2, x2, 16
${RET}`+S1+`text:
addi x2, x2, -16
sw x1, 12(x2)
sw x8, 8(x2)
addi x8, x11, 3
sb x0, 0(x8)
digit:
jal x1, divide
addi x11, x11, 48
addi x8, x8, -1
sb x11, 0(x8)
bne x10, x0, digit
addi x10, x8, 0
lw x8, 8(x2)
lw x1, 12(x2)
addi x2, x2, 16
${RET}divide:
addi x5, x0, 0
addi x6, x0, 10
again:
bltu x10, x6, done
addi x10, x10, -10
addi x5, x5, 1
jal x0, again
done:
addi x11, x10, 0
addi x10, x5, 0
${RET}`,A),rec:asm(REC,A),shelf1:asm(REC.split("\n").filter(l=>!l.includes("x2, x2")).join("\n").replace(/12\(x2\)/g,"0x130(x0)").replace(/8\(x2\)/g,"0x134(x0)"),A),nostop:asm(REC.replace("bne x11, x0, more\naddi x10, x0, 0\n"+RET+"more:\n",""),A),over:asm(`jal x1, copy${END}copy:
addi x2, x2, -32
sw x1, 28(x2)
addi x5, x0, 0x100
addi x6, x2, 12
addi x7, x0, 5
next:
${COPYL}lw x1, 28(x2)
addi x2, x2, 32
${RET}other:
addi x9, x0, 1
jal x0, other`,A),bad:asm(`jal x1, make
addi x11, x0, 5
addi x12, x0, 0x120
jal x1, report${END}make:
addi x2, x2, -32
sw x1, 28(x2)
addi x6, x2, 12
addi x10, x6, 0
addi x5, x0, 0x100
addi x7, x0, 5
next:
${COPYL}addi x2, x2, 32
${RET}report:
`+REP8+S1,A),ask:asm(`addi x10, x0, 20
jal x1, ask
sw x10, 0x130(x0)
addi x10, x0, 12
jal x1, ask
sw x10, 0x134(x0)${END}`+ASK,A),c:asm(`addi x10, x0, 0x100
addi x11, x0, 5
jal x1, sumc${END}`+CSRC,A),c0:asm(`addi x10, x0, 0x100
addi x11, x0, 0
jal x1, sumc${END}`+CSRC,A),cminus:asm(`addi x10, x0, 0x100
addi x11, x0, 5
jal x1, sumc${END}`+CSRC.replace("add x7, x7","sub x7, x7"),A),hand:asm(`addi x10, x0, 0x100
addi x11, x0, 5
jal x1, sum${END}`+S1,A),mainAlone:asm(F1,{...A,blank:["sum"]}),sumAlone:asm(S1,A),linked:asm(F1+S1,A),linked2:asm(S1+"main:\n"+F1,A),empty:asm(F1.replace("x11, x0, 5","x11, x0, 0")+S1,A),reader:asm(`addi x5, x0, 0x140
addi x7, x0, 0
next:
lw x6, 0(x5)
lw x28, 4(x5)
addi x5, x5, 8
beq x6, x0, end
addi x29, x0, 1
beq x6, x29, plus
sub x7, x7, x28
jal x0, next
plus:
add x7, x7, x28
jal x0, next${END}`)};const WORDS=[1,7,1,3,2,4,0],W40=(L3,a)=>Object.fromEntries(L3.map((v,i)=>[a+4*i,v]));const L=LISTS,r=(k,o={})=>run(P[k],{mem:{...L,...o.mem},...o,...o.mem?{mem:{...L,...o.mem}}:{}});const R={sum:run(P.sum,{mem:W40(L1,64)}),largest:r("largest"),three:r("three",{mem:{288:7},x0:{28:3}}),idx2:r("idx2"),idx5:r("idx5"),ptrA:r("ptrA",{mem:{384:256}}),ptrB:r("ptrB",{mem:{384:256}}),text:r("text",{mem:{288:25}}),text0:r("text",{mem:{288:0}}),copied:r("copied"),fixed:r("fixed",{max:3e3}),twice:r("twice"),lost:r("lost",{max:600}),five:r("five"),kept:r("kept"),wreck:r("wreck",{until:q=>q.get(0)!==P.wreck[0].w}),safe:r("safe"),whole:r("whole"),whole9:r("whole",{x0:{8:9}}),rec:r("rec"),shelf1:r("shelf1",{max:400}),over:r("over"),stranger:r("over",{mem:{272:64},max:60}),bad:r("bad"),ask:r("ask",{mem:{508:512}}),c:r("c"),c0:r("c0"),cminus:r("cminus"),hand:r("hand"),linked:r("linked"),linked2:r("linked2",{from:P.linked2.labels.main}),part:run(P.mainAlone,{max:60}),empty:r("empty",{max:3120}),reader:r("reader",{mem:W40(WORDS,320)})};const RUNAWAY=(()=>{let calls2=0,hit=null,un=null;const q=run(P.nostop,{mem:L,walk:1,max:4e4,until:z=>{if(z.pc===P.nostop.labels.add)calls2++;if(!hit&&z.x[2]<284)hit=[calls2,z.x[2]];if(z.pc<68&&!decode(z.get(z.pc))){un=[calls2,z.pc];return true}return false}});return{run:q,hit,un,sp:n=>TOP-16*n}})();const CTEXT=["int sum(int *list, int n) {","int total = 0;","for (int i = 0; i < n; i = i + 1)","total = total + list[i];","return total; }"];const HEADER=["TALY",0,288,0],FILE={code:4*P.whole.length,image:288,all:16+288};const calls=(R2,start="main",top=TOP)=>{const EV=[[0,[{fn:start,note:null,lo:top,hi:top,since:0}]]],K=new Map;let S=EV[0][1];const lab=Object.fromEntries(Object.entries(R2.P.labels).map(([k,v])=>[v,k]));R2.tr.forEach((q,i)=>{const n=i+1,o=q.q;if(!o)return;const last=S[S.length-1];if(o.name==="jal"&&o.rd===1)S=[...S,{fn:lab[q.next]??"?",note:q.pc+4,lo:last.lo,hi:last.lo,since:n}];else if(o.name==="addi"&&o.rd===2&&o.rs1===2)S=[...S.slice(0,-1),{...last,lo:o.imm<0?last.hi+o.imm:last.hi,since:n}];else if(o.name==="jalr"&&o.rd===0&&S.length>1)S=S.slice(0,-1);else{if(q.st&&q.st[0]>=28672){if(!K.has(q.st[0]))K.set(q.st[0],[]);K.get(q.st[0]).push([n,o.rs2===1?"note":o.rs2===8?"kept":"number"])}return}EV.push([n,S])});return{at:n=>{let k=0;while(k+1<EV.length&&EV[k+1][0]<=n)k++;return EV[k][1]},kind:(n,a)=>{let v=null;for(const[m,w2]of K.get(a)??[])if(m<=n)v=w2;return v}}};const ok=(c,s)=>{if(!c)throw Error("programs/model.js: "+s)},w=(k,a)=>word(P[k][a/4-P[k][0].at/4].w),f=(k,a)=>R[k].at(R[k].N,a);ok(P.sum.map(q=>word(q.w)).join()==="04000293,00500313,00000393,0002AE03,01C383B3,00428293,FFF30313,FE0318E3,04702A23,0000006F"&&f("sum",84)===25&&R.sum.N===30,"SUM");ok(w("largest",16)==="01C3D463"&&P.largest.labels.skip===24&&P.largest.labels.end===40&&f("largest",288)===9,"LARGEST");ok(f("three",288)===10,"three lines");ok(R.idx2.x(4,6)===264&&R.idx2.x(4,28)===9&&R.idx5.x(4,6)===276&&R.idx5.x(4,28)===5,"number i");ok(f("ptrA",384)===260&&f("ptrA",256)===7&&f("ptrB",256)===11&&f("ptrB",384)===256,"pointer");ok(R.text.N===28&&[1,2,3].map(i=>R.text.byte(28,288+i)).join()==="50,53,0"&&R.text0.byte(99,290)===48,"text");ok(P.copied.length===19&&R.copied.N===49&&P.twice.length===17&&R.twice.N===55,"copied");ok(f("fixed",288)===14&&f("fixed",292)===0&&!R.fixed.tr.some(q=>q.pc===28),"fixed");ok(f("twice",288)===25&&f("twice",292)===14,"twice");ok(spell("jalr x0, 0(x1)")===32871,"jalr");ok(R.lost.tr.findIndex(q=>q.pc===44)===34&&f("lost",292)===0&&f("five",292)===14&&f("kept",292)===14,"notes");ok(word(f("wreck",0))==="00190513"&&word(f("wreck",4))==="00500000","wreck");ok(R.safe.x(R.safe.N,8)===9&&f("safe",288)===25,"safe");ok(R.whole.N===153&&P.whole.length*4===208&&FILE.all===304,"whole");ok(R.rec.tr.filter(q=>q.pc===64).map(q=>q.y).join()==="2,6,15,18,25","rec");ok(R.shelf1.tr.filter(q=>q.q.name==="add").slice(0,4).map(q=>q.y).join()==="2,4,6,8","one shelf");ok(RUNAWAY.hit.join()===[2031,268].join()&&RUNAWAY.un.join()===[2046,36].join(),"runaway");ok(R.over.end==="refused"&&R.over.pc===2&&R.stranger.x(60,9)===1,"over");ok(f("bad",288)===35,"bad "+f("bad",288));ok(f("ask",304)===512&&f("ask",308)===532&&f("ask",508)===544,"ask");ok(R.c.N===44&&R.hand.N===32&&R.c.x(44,10)===25&&R.cminus.x(44,10)===-25&&R.c0.N===9&&R.c0.x(9,10)===0,"C");ok(w("mainAlone",8)==="000000EF"&&w("linked",8)==="00C000EF"&&w("linked2",40)==="FD9FF0EF"&&R.linked.N===33&&f("linked2",288)===25,"linker");ok(R.empty.x(3e3,11)===-599&&R.empty.x(3e3,10)===2652,"empty");ok(R.reader.tr.filter(q=>q.rd===7).slice(1).map(q=>q.y).join()==="7,10,6","reader");{const C=calls(R.whole),n=R.whole.tr.findIndex(q=>q.pc===196),S=C.at(n);ok(S.map(q=>q.fn).join()==="main,report,sum,text,divide".replace("sum,","")&&S.map(q=>q.note).join()===",16,64,136"&&S[2].lo===32732,"frames")}if(typeof process!=="undefined"&&process.argv?.[1]?.endsWith("programs/model.js"))console.log(process.argv[2]==="json"?JSON.stringify(Object.fromEntries(Object.entries(P).map(([k,q])=>[k,{code:q.map(z=>[z.at,word(z.w)]),n:R[k]?.N,pcs:R[k]?.tr.slice(0,400).map(z=>z.pc),x:R[k]?Array.from({length:32},(_,i)=>u32(R[k].x(R[k].N,i))):null}]))):"model ok "+Object.entries(R).map(([k,q])=>k+" "+q.N).join(", "));export{CTEXT,FILE,HEADER,L1,L2,LISTS,P,R,RET,RUNAWAY,SUMF,TOP,W40,WORDS,asm,calls,decode,hx,run,spell,word};
