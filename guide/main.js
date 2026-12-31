/* Dimensionless examples in the article. All calculations run locally. */
(() => {
  'use strict';
  const byId = id => document.getElementById(id);
  const write = (id, value) => { byId(id).textContent = value; };
  const curve = (xmax, f) => Array.from({length: 1201}, (_, i) => f(xmax*i/1200));

  function shape(svg,tag,attributes,text) {
    const el = document.createElementNS('http://www.w3.org/2000/svg',tag);
    for(const [key,value] of Object.entries(attributes)) el.setAttribute(key,value);
    if(text !== undefined) el.textContent = text;
    svg.appendChild(el);
    return el;
  }
  function plot(id, xmax, ymin, ymax, xticks, yticks, data) {
    const svg=byId(id), left=53, right=521, top=13, bottom=203;
    const sx=t=>left+(right-left)*t/xmax;
    const sy=y=>top+(bottom-top)*(ymax-y)/(ymax-ymin);
    const line=(x1,y1,x2,y2,cls)=>shape(svg,'line',{x1,y1,x2,y2,class:cls});
    for(const y of yticks) {
      line(left,sy(y),right,sy(y),y===0?'axis zero':'axis');
      shape(svg,'text',{x:left-11,y:sy(y)+5,'text-anchor':'end'},String(y).replace('-','−'));
    }
    for(const x of xticks) {
      const px=sx(x);
      line(px,bottom,px,bottom+5,'axis');
      shape(svg,'text',{x:px,y:bottom+25,'text-anchor':'middle'},String(x));
    }
    for(const [values,tone] of data) {
      const d=values.map((y,i) => (i?'L':'M')+sx(i*xmax/(values.length-1)).toFixed(2)+' '+sy(y).toFixed(2)).join('');
      shape(svg,'path',{d,class:'trace '+tone});
    }
    const bar=line(left,top,left,bottom,'guide');
    const dots=data.map(([,tone])=>shape(svg,'circle',{r:5.6,class:'dot '+tone}));
    return function locate(x) {
      bar.setAttribute('x1',sx(x));
      bar.setAttribute('x2',sx(x));
      return data.map(([values],i)=>{
        const value=values[Math.round(x/xmax*(values.length-1))];
        dots[i].setAttribute('cx',sx(x));
        dots[i].setAttribute('cy',sy(value));
        return value;
      });
    };
  }
  function control(id, update) {
    const range=byId(id);
    const buttons=Array.from(document.querySelectorAll('button[data-for="'+id+'"]'));
    function draw() {
      const hint=update(Number(range.value));
      range.setAttribute('aria-valuetext',hint);
      for(const b of buttons) b.setAttribute('aria-pressed',String(Number(b.dataset.value)===Number(range.value)));
    }
    for(const b of buttons) b.addEventListener('click',()=>{range.value=b.dataset.value;draw();});
    range.addEventListener('input',draw);
    draw();
  }

  // Equations (8) and (13), D = 5, sinh² η = 1/2.
  const mixture = plot('mixturePlot', 100, .7, 2, [0,25,50,75,100], [.7,1,1.5,2], [
    [curve(100, () => 1), 'ink dashed'],
    [curve(100, x => 1+x/100), 'orange'],
    [curve(100, x => .7+1.05*x/100), 'sea']
  ]);
  control('mix', x => {
    const [rest, tilted, entropy] = mixture(x);
    write('mixValue', x+'%');
    write('rest', rest.toFixed(2));
    write('tilted', tilted.toFixed(2));
    write('entropy', entropy.toFixed(3));
    return x+' percent tensor';
  });

  // At each event the affine profile gives a quadratic in the scale.
  // Interpolation at -1, 0 and 1 uses the paired rows of Section 3.2.
  const rows = [
    ['0', 36, 36, 1152, 1152], ['e₀', 140, 68, 6643, 4339],
    ['−e₀', 68, 140, 4339, 6643], ['e₁', 56, 128, 4375, 6679],
    ['−e₁', 128, 56, 6679, 4375], ['±e₂', 36, 36, 1152, 1152],
    ['±e₃', 64, 64, 1208, 1208]
  ];
  const sampleTable=rows.map(([event,...data])=>{
    const row=byId('samples').insertRow();
    const label=document.createElement('th');
    label.scope='row'; label.textContent=event;
    row.appendChild(label);
    return [row.insertCell(),row.insertCell(),...data];
  });
  const decimal=x=>String(Number(x.toFixed(2)));
  control('strength', s=>{
    const interpolate=(c,p,m)=>c+(p-m)*s/2+((p+m)/2-c)*s*s;
    for(const [a,b,p,m,q,n] of sampleTable) {
      a.textContent=decimal(interpolate(36,p,m));
      b.textContent=decimal(interpolate(1152,q,n));
    }
    write('amplitude',s.toFixed(2));
    write('finite',(36+76*s*s/15).toFixed(4));
    return s.toFixed(2)+' times the traveling amplitudes';
  });

  // Antiderivatives of local cell polynomials on s<t or on the diagonal.
  function pairing(left,right,p,q,diagonal=false) {
    const h=2/left.length;
    let primitive=0, integral=0;
    for(let i=0;i<left.length;i++) {
      const weighted=(coeff,x,d,n)=>{
        let c=coeff;
        for(let l=0;l<n;l++) c=[...c,0].map((v,j)=>v*x+(j?c[j-1]*d:0));
        return c;
      };
      const a=weighted(left[i],i*h,h,p), b=weighted(right[i],2-i*h,-h,q);
      const inner=diagonal?a:[primitive,...a.map((x,k)=>h*x/(k+1))];
      inner.forEach((v,j)=>b.forEach((w,k)=>{integral+=h*v*w/(j+k+1);}));
      if(!diagonal) primitive=inner.reduce((x,y)=>x+y,0);
    }
    return integral;
  }
  function spline(values) {
    // All slider grids are dyadic, so every retained spacing equals h.
    const m=values.length-1, h=2/m;
    const d=Array(m+1).fill(0), c=Array(m+1).fill(0);
    for(let i=1;i<m;i++) {
      const rhs=6*(values[i+1]-2*values[i]+values[i-1])/(h*h);
      c[i]=1/(4-c[i-1]);
      d[i]=(rhs-d[i-1])*c[i];
    }
    for(let i=m-1;i>0;i--) d[i]-=c[i]*d[i+1];
    const q=[], second=[];
    for(let i=0;i<m;i++) {
      q.push([values[i],values[i+1]-values[i]-h*h*(2*d[i]+d[i+1])/6,
              h*h*d[i]/2,h*h*(d[i+1]-d[i])/6]);
      second.push([d[i],d[i+1]-d[i]]);
    }
    return [q,second];
  }
  const exact=23755/3276, eta=.25;
  function finiteErrors(m,sigma,power) {
    // The average of the cubic is f + (gamma*rho)^2 f''/18 exactly.
    const rho=(sigma/eta)**(1/power), tau2=(1.25*rho)**2;
    const shift=2*sigma/((4725/32)*eta*rho**6);
    if(power===12) while(m>1 && 2/m<Math.sqrt(Math.SQRT2*shift)) m/=2;
    const re=[], im=[];
    for(let i=0;i<=m;i++) {
      const s=2*i/m-1;
      re.push(1-2*s*s-4*tau2/18-shift);
      im.push(2*s-s**3-6*s*tau2/18-shift);
    }
    let energy=36*eta**2, L=0, A=0, B=0;
    for(const values of [re,im]) {
      const [q,d]=power===12?spline(values):
          [values.slice(0,-1).map((u,i)=>[u,values[i+1]-u]),null];
      const jump=(x,y)=>315/4*(pairing(x,y,1,3)+pairing(y,x,3,1)-pairing(x,y,2,2,true));
      energy+=105/4*pairing(q,q,3,3);
      if(power===10) L+=jump(q,q);
      if(power===12) {
        L+=105/8*(pairing(d,q,3,3)+pairing(q,d,3,3));
        A+=jump(d,q);
        B+=105/4*pairing(d,d,3,3);
      }
    }
    const first=energy-tau2/9*L;
    const second=first-tau2**2*((2/792-2/18**2)*A-B/18**2);
    return [Math.abs(first-exact),Math.abs(second-exact),m+1];
  }
  const noiseRows=['10⁻⁵','10⁻⁷','10⁻⁹','10⁻¹¹'].map((value,i)=>{
    const row=byId('noiseRows').insertRow(), label=document.createElement('th');
    label.scope='row'; label.textContent=value; row.appendChild(label);
    return [5+2*i,...Array.from({length:4},()=>row.insertCell())];
  });
  const noiseError=x=>x>=1e-3?x.toPrecision(3):x.toExponential(2).replace('e-','e−');
  control('resolution', exponent=>{
    const m=2**exponent;
    write('eventCount',(m+1).toLocaleString('en-US'));
    for(const [power,direct,linear,first,second] of noiseRows) {
      const sigma=10**(-power), [e1,e2,n]=finiteErrors(m,sigma,12);
      direct.textContent=noiseError(finiteErrors(m,sigma,8)[0]);
      linear.textContent=noiseError(finiteErrors(m,sigma,10)[0]);
      first.textContent=noiseError(e1);
      second.textContent=noiseError(e2);
      if(power===7) {
        write('firstError',e1.toPrecision(5));
        write('correctedError',e2.toPrecision(5));
        write('noiseCaption','At σ = 10⁻⁷ the two highlighted estimates use the same spline through '+
          n.toLocaleString('en-US')+' of '+(m+1).toLocaleString('en-US')+
          ' events. The radius ratio ρⱼ is the jth root of 4σ. Error signs are +, +, −, − in increasing angular order.');
      }
    }
    return (m+1)+' events';
  });

  // Plane-wave response. The series avoids cancellation in the small-x limit.
  function response(x) {
    if (x >= 1) return 630/x**4*(2*x*x/15-1+3/x**2*(1-(Math.sin(x)/x)**2));
    let term=6, sum=term;
    for(let j=1;j<=11;j++) {
      term*=-4*x*x/((2*j+7)*(2*j+8));
      sum+=term;
    }
    return sum;
  }
  const freq=plot('frequencyPlot',12,0,7,[0,3,6,9,12],[0,3,6,7],[
    [curve(12,()=>7),'orange dashed'], [curve(12,response),'sea']
  ]);
  control('frequency', x=>{
    freq(x);
    write('freqValue',x.toFixed(2));
    write('response',response(x).toFixed(4));
    return 'Frequency times radius '+x.toFixed(2);
  });

  // Proposition 5. The plotted quantity is the R² coefficient of ΔS_R/κ_R.
  const sphere=plot('spherePlot',.6,0,5,[0,.15,.3,.45,.6],[0,1,2,3,4,5],[
    [curve(.6,()=>0),'ink dashed'], [curve(.6,v=>32*v/(15*(1-v*v)**3)),'orange']
  ]);
  control('speed', v=>{
    const [axial,transverse]=sphere(v);
    write('speedValue',v.toFixed(2));
    write('axial',axial.toFixed(5));
    write('transverse',transverse.toFixed(5));
    return v.toFixed(2)+' times the speed of light';
  });

  // Static quadrupole in the modular-flow supplement.
  function gap(t) {
    const w=1/Math.cosh(t/2)**2;
    return w*(10+4*w+w*w)/15;
  }
  const orbit=plot('orbitPlot',6,.7,1.75,[0,2,4,6],[.7,1,1.4,1.75],[
    [curve(6,t=>1.75-.75*gap(t)),'sea'], [curve(6,t=>.7+.3*gap(t)),'orange']
  ]);
  control('tau', t=>{
    const [tensor,vector]=orbit(t);
    write('tauValue',t.toFixed(2));
    write('tensor',tensor.toFixed(4));
    write('vector',vector.toFixed(4));
    return 'Modular rapidity '+t.toFixed(2);
  });
})();

/* Evolvion guide interface */
;(() => {
  if (typeof document === 'undefined' || !document.currentScript || document.getElementById('evg-assets')) return
  const css = document.createElement('link'), js = document.createElement('script')
  css.id = 'evg-assets'
  css.rel = 'stylesheet'
  css.href = 'guide/evolvion.css?v=b7ea2f2ce429'
  js.src = 'guide/evolvion.js?v=b7ea2f2ce429'
  document.head.append(css, js)
})()
/* End Evolvion guide interface */
