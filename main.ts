import{mkdirSync,readdirSync,readFileSync,writeFileSync}from'node:fs';
const vE={e:'#VALUE!'},eN={e:'#N/A'},eR={e:'#REF!'},eD={e:'#DIV/0!'},eU={e:'#NUM!'},eC={e:'#CIRC!'},eM={e:'#NAME?'};
const e=v=>v&&typeof v=='object';
const F=x=>isFinite(x)?x:eU;
const NRE=/^ *([+-]?(?:\d*\.?\d+|\d+\.)(?:[eE][+-]?\d+)?) *(%?) *$/;
const N=v=>v===+v?v:v==null?0:e(v)?v:v===!!v?v?1:0:((m=>m?m[2]?+m[1]/100:+m[1]:vE)(NRE.exec(v)));
const X=n=>Number(n.toPrecision(15))+'';
const T=v=>v===v+''?v:v==null?'':e(v)?v:v===!!v?v?'TRUE':'FALSE':X(v);
const B=v=>v===!!v?v:e(v)?v:v==null?false:v===+v?v!==0:({TRUE:true,FALSE:false}[v.toUpperCase()]??vE);
const K=v=>v===+v?0:v===v+''?1:2;
const nz=(v,o)=>v==null?(o===+o?0:o===o+''?'':false):v;
const C=(a,b)=>{a=nz(a,b);b=nz(b,a);const x=K(a),y=K(b);if(x!==y)return x<y?-1:1;if(x==1){a=a.toLowerCase();b=b.toLowerCase();}return a<b?-1:a>b?1:0;};
const EP=-2209161600000;
const TK=/\s*(?:(\d+(?:\.\d+)?)|("(?:[^"]|"")*")|(\$?[A-Z]\$?[1-9]\d{0,2}(?::\$?[A-Z]\$?[1-9]\d{0,2})?)(?![A-Za-z0-9_.(])|([A-Za-z_][A-Za-z0-9_.]*)|(<>|<=|>=|[-+*/^&=<>%(),]))/y;
const co=s=>[s.charCodeAt(0)-64,+s.slice(1)];
function tk(s){const o=[];let i=0;for(;;){TK.lastIndex=i;const m=TK.exec(s);if(!m)break;i=TK.lastIndex;let g=0;while(m[++g]===undefined);o.push(g<3?['l',g==1?+m[g]:m[g].slice(1,-1).replaceAll('""','"')]:g==3?['r',m[g].replaceAll('$','')]:g==4?['w',m[g].toUpperCase()]:['o',m[g]]);}return o;}
function P(src){const t=tk(src);let i=0;
const s=v=>t[i]?.[0]=='o'&&t[i][1]==v;
const ex=v=>{if(!s(v))throw 0;i++;};
const bi=(nx,ops)=>()=>{let a=nx();while(ops.includes(t[i]?.[1])){const o=t[i++][1];a=['b',o,a,nx()];}return a;};
const pr=()=>{const x=t[i++];if(!x)throw 0;
if(x[0]=='l')return x;
if(x[0]=='r'){const p=x[1].split(':'),A=co(p[0]);if(!p[1])return['r',A[0],A[1]];const D=co(p[1]);return['g',Math.min(A[0],D[0]),Math.min(A[1],D[1]),Math.max(A[0],D[0]),Math.max(A[1],D[1])];}
if(x[0]=='w'){if(s('(')){i++;const a=[];while(!s(')')){a.push(cp());if(!s(','))break;i++;}ex(')');return['f',x[1],a];}return x[1]=='TRUE'||x[1]=='FALSE'?['l',x[1]=='TRUE']:['n',x[1]];}
if(x[1]=='('){const z=cp();ex(')');return z;}throw 0;};
const un=()=>{if(s('-')||s('+')){const o=t[i++][1];return['u',o,un()];}return pr();};
const pc=()=>{let a=un();while(s('%')){i++;a=['p',a];}return a;};
const pw=bi(pc,'^'),pd=bi(pw,'*/'),sm=bi(pd,'+-'),cc=bi(sm,'&'),cp=bi(cc,'<><=>=');
const z=cp();if(t[i])throw 0;return z;}
const G=s=>s[0]=="'"?s.slice(1):s=='TRUE'?true:s=='FALSE'?false:/^-?\d+(\.\d+)?$/.test(s)?+s:s;
const fm=v=>e(v)?v.e:v===!!v?v?'TRUE':'FALSE':v===v+''?JSON.stringify(v):v+'';
function rf(n,o){const k=n[0];if(k=='r')o.push([n[1],n[2],n[1],n[2]]);else if(k=='g')o.push(n.slice(1));else if(k=='f')for(const a of n[2])rf(a,o);else if(k=='b'){rf(n[2],o);rf(n[3],o);}else if(k=='u')rf(n[2],o);else if(k=='p')rf(n[1],o);}
function run(text){
const at=new Map();
for(const l of text.split('\n')){if(!l)continue;const p=l.split('\t'),ref=p[0],c=ref.charCodeAt(0)-64,r=+ref.slice(1),ct=p[1],f=ct[0]=='=';
at.set(r*32+c,{c,r,f,ref,ast:f?P(ct.slice(1)):null,val:f?undefined:G(ct)});}
const L=[...at.values()].filter(x=>x.f);
const dep=new Map();
for(const x of L){const rs=[];rf(x.ast,rs);dep.set(x,L.filter(y=>rs.some(q=>y.c>=q[0]&&y.c<=q[2]&&y.r>=q[1]&&y.r<=q[3])));}
const circ=new Set();
for(const x of L){const s=new Set();const go=y=>y===x||!s.has(y)&&(s.add(y),dep.get(y).some(go));if(dep.get(x).some(go))circ.add(x);}
const V=(c,r)=>{const x=at.get(r*32+c);if(!x)return null;if(!x.f||circ.has(x))return x.f?eC:x.val;if(x.val===undefined)x.val=ev(x.ast)??0;return x.val;};
const Q=n=>n[0]=='g'?n.slice(1):n[0]=='r'?[n[1],n[2],n[1],n[2]]:null;
const S=q=>{const o=[];for(let r=q[1];r<=q[3];r++)for(let c=q[0];c<=q[2];c++)o.push(V(c,r));return o;};
const W=v=>e(v)?v:Math.trunc(v);
const K2=(v,l,t)=>{let f=-1;for(let k=0;k<l.length;k++){const x=l[k];if(x==null||e(x)||K(x)!==K(v))continue;const o=C(x,v);if(!t){if(!o)return k;}else if(t*o<=0)f=k;else break;}return f;};
const M=a=>{const o=[];for(const x of a){const q=Q(x);if(q){for(const v of S(q)){if(e(v))return v;if(v===+v)o.push(v);}}else{const v=N(ev(x));if(e(v))return v;o.push(v);}}return o;};
const ac=(a,l,h)=>a.length>=l&&a.length<=h;
const sm2=(a,d)=>{const x=M(a);if(x.e)return x;const s=x.reduce((p,q)=>p+q,0);return d?(x.length?F(s/x.length):eD):F(s);};
const mm=(a,g)=>{const x=M(a);if(x.e)return x;return x.reduce((m,v)=>g>0?v<m?v:m:v>m?v:m,x.length?x[0]:0);};
const sd=(a,l)=>{if(!ac(a,1,2))return vE;const t=T(ev(a[0]));if(e(t))return t;const n=a.length==2?W(N(ev(a[1]))):1;if(e(n))return n;if(n<0)return vE;return l?t.slice(0,n):n==0?'':t.slice(-n);};
const pt=(a,k)=>{if(!ac(a,1,1))return vE;let n=N(ev(a[0]));if(e(n))return n;n=Math.floor(n);if(n<61||n>2958465)return eU;const d=new Date(EP+n*864e5);return[d.getUTCFullYear(),d.getUTCMonth()+1,d.getUTCDate()][k];};
const pre=a=>{const v=ev(a[0]);if(e(v))return v;if(v==null)return eN;const q=Q(a[1]);if(!q)return vE;return[v,q];};
const FN={
SUM:a=>sm2(a,0),
AVERAGE:a=>sm2(a,1),
MIN:a=>mm(a,1),
MAX:a=>mm(a,-1),
COUNT:a=>{let n=0;for(const x of a){const q=Q(x);if(q){n+=S(q).filter(v=>v===+v).length;continue;}const v=ev(x);n+=v===+v?1:v===!!v||v===v+''&&!e(N(v))?1:0;}return n;},
IF:a=>{if(!ac(a,2,3))return vE;const c=B(ev(a[0]));if(e(c))return c;if(c)return ev(a[1]);return a.length==3?ev(a[2]):false;},
VLOOKUP:a=>{if(!ac(a,3,4))return vE;const p=pre(a);if(p.e)return p;const[v,q]=p;const col=W(N(ev(a[2])));if(e(col))return col;const ap=a.length==4?B(ev(a[3])):true;if(e(ap))return ap;if(col<1)return vE;if(col>q[2]-q[0]+1)return eR;const k=K2(v,S([q[0],q[1],q[0],q[3]]),ap?1:0);if(k<0)return eN;return V(q[0]+col-1,q[1]+k);},
INDEX:a=>{if(!ac(a,2,3))return vE;const q=Q(a[0]);if(!q)return vE;let row=W(N(ev(a[1])));if(e(row))return row;let col=1;if(a.length==3){col=W(N(ev(a[2])));if(e(col))return col;}else if(q[1]==q[3]&&q[2]>q[0]){col=row;row=1;}if(row<1||col<1)return vE;if(row>q[3]-q[1]+1||col>q[2]-q[0]+1)return eR;return V(q[0]+col-1,q[1]+row-1);},
MATCH:a=>{if(!ac(a,2,3))return vE;const p=pre(a);if(p.e)return p;const[v,q]=p;let t=1;if(a.length==3){t=W(N(ev(a[2])));if(e(t))return t;t=Math.sign(t);}if(q[1]!=q[3]&&q[0]!=q[2])return eN;const k=K2(v,S(q),t);return k<0?eN:k+1;},
CONCAT:a=>{let s='';for(const x of a){const q=Q(x);for(const v of q?S(q):[ev(x)]){const t=T(v);if(e(t))return t;s+=t;}}return s;},
LEFT:a=>sd(a,true),
RIGHT:a=>sd(a,false),
LEN:a=>{if(!ac(a,1,1))return vE;const t=T(ev(a[0]));return e(t)?t:t.length;},
DATE:a=>{if(!ac(a,3,3))return vE;const p=a.map(x=>W(N(ev(x))));for(const v of p)if(e(v))return v;const[y,m,d]=p;if(y<1900||y>9999)return eU;const s=Math.round((Date.UTC(y,m-1,1)-EP)/864e5)+d-1;return s<61||s>2958465||s!==s?eU:s;},
YEAR:a=>pt(a,0),
MONTH:a=>pt(a,1),
DAY:a=>pt(a,2),
};
function ev(n){const k=n[0];
if(k=='l')return n[1];
if(k=='r')return V(n[1],n[2]);
if(k=='g')return vE;
if(k=='n')return eM;
if(k=='u'){const v=ev(n[2]);if(n[1]=='+')return v;const x=N(v);return e(x)?x:-x||0;}
if(k=='p'){const x=N(ev(n[1]));return e(x)?x:x/100;}
if(k=='f'){const f=FN[n[1]];return f?f(n[2]):eM;}
const op=n[1],a=ev(n[2]),b=ev(n[3]);
if(op=='&'){const s=T(a);if(e(s))return s;const t=T(b);return e(t)?t:s+t;}
if('=<>'.includes(op[0])){if(e(a))return a;if(e(b))return b;const o=C(a,b);return o==0?(op=='='||op[1]=='='):o<0?op[0]=='<':op[0]=='>'||op=='<>';}
const x=N(a);if(e(x))return x;const y=N(b);if(e(y))return y;
if(op!='^'){if(op=='+')return F(x+y);if(op=='-')return F(x-y);if(op=='*')return F(x*y);return y==0?eD:F(x/y);}
if(x==0)return y==0?eU:y<0?eD:0;
const p=x**y;return Number.isNaN(p)?eU:F(p);}
const out=[];for(const x of at.values())if(x.f)out.push(x.ref+'\t'+fm(V(x.c,x.r)));
return out.join('\n')+(out.length?'\n':'');
}
const I=process.env.MAKEFUN_INPUT_DIR||'/input',O=process.env.MAKEFUN_OUTPUT_DIR||'/output';
for(const id of readdirSync(I).sort()){const d=O+'/'+id;mkdirSync(d,{recursive:true});writeFileSync(d+'/values.txt',run(readFileSync(I+'/'+id+'/workbook.txt','utf8')));}
